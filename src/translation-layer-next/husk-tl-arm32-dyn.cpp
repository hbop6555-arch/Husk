/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * The 32-bit translation layer's CPU on Dynarmic (azahar-emu/dynarmic, 0BSD), an ARM32 JIT:
 * A32, Thumb-2, VFP and NEON, compiled to arm64 in Husk's JIT region.
 *
 * Imports and the return sentinel are ARM svc instructions the loader writes into their
 * slots (husk-tl-arm32.c), so a call to an import traps to CallSVC here and is served by the
 * same do_import the interpreter uses. Guest memory is one flat block, mapped into Dynarmic's
 * page table so loads and stores are inline.
 *
 * Dynarmic's Run() is not reentrant, and an import can call back into guest code (a JNI call
 * into Java that calls a native method, pthread_once, a sort comparator), so each host thread
 * keeps one Jit per call depth. Each Jit has its own code cache taken from the JIT region, which is never given back, so
 * a thread's Jits outlive it and serve the next thread (see Pool).
 *
 * A code cache that fills is emptied and the code compiled again as it is met. Dynarmic did that on the spot, in the
 * middle of a run, which left the run's table of return addresses pointing into code that was about to be overwritten;
 * scripts/build_dynarmic_ios.sh makes it ask here first (husk_dynarmic_cache_full), and the cache is emptied between two
 * runs instead. A Jit whose cache fills again within two minutes is running more code than fits (Unreal Engine 3's game
 * thread: Batman: Arkham Origins ran its menu at 50 frames a second and its first fight at a crawl, compiling the same
 * code over and over); it is replaced by one with a cache four times the size, up to Dynarmic's 128 MiB.
 */
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <memory>
#include <mutex>
#include <optional>
#include <vector>

#include <dynarmic/interface/A32/a32.h>
#include <dynarmic/interface/A32/config.h>
#include <dynarmic/interface/A32/coprocessor.h>
#include <mach/mach_time.h>
#include <dynarmic/interface/exclusive_monitor.h>

#include "husk-tl-arm32-dyn.h"

extern "C" {
#include "husk-tl-xmem.h"
void tl_log_line(const char *fmt, ...);
}

using namespace Dynarmic;

/* ------------------------------------------------------------------ code memory (oaknut, HUSK_XMEM) */

static std::mutex g_xmem_lock;

extern "C" bool husk_dynarmic_code_alloc(std::size_t size, std::uint32_t **rx, std::uint32_t **rw)
{
    std::lock_guard<std::mutex> lk(g_xmem_lock);
    char err[200] = {0};
    if (!tl_xmem_open((size_t)512 << 20, err, sizeof(err))) {
        tl_log_line("a32dyn: no JIT memory: %s", err);
        return false;
    }
    uint8_t *x = nullptr, *w = nullptr;
    if (!tl_xmem_alloc(size, &x, &w)) {
        tl_log_line("a32dyn: JIT region full (wanted %zu KiB; %zu of %zu MiB used)", size >> 10,
                    tl_xmem_used() >> 20, tl_xmem_size() >> 20);
        return false;
    }
    *rx = reinterpret_cast<std::uint32_t *>(x);
    *rw = reinterpret_cast<std::uint32_t *>(w);
    return true;
}

extern "C" void husk_dynarmic_code_flush(const void *rx, std::size_t size)
{
    tl_xmem_flush(rx, size);
}

/* ------------------------------------------------------------------ state */

extern "C" void tl_a32_fault_report(const char *what, const std::uint32_t *r);   /* husk-tl-arm32.c */

namespace {

constexpr std::size_t kMaxJits = 64;
constexpr std::size_t kCodeCache = (std::size_t)24 << 20;
constexpr std::size_t kCodeCacheMax = (std::size_t)128 << 20;     /* Dynarmic's arm64 backend takes no more */
constexpr std::size_t kCodeCacheMin = (std::size_t)4 << 20;       /* the least a new Jit takes when the region is nearly full */
constexpr std::size_t kRegionReserve = (std::size_t)48 << 20;     /* of the JIT region, left for the Jits of threads to come */
constexpr std::uint64_t kRefillMs = 120000;                       /* a cache that fills again this soon is too small */
constexpr std::uint32_t kPage = 4096;

using PageTable = std::array<std::uint8_t *, A32::UserConfig::NUM_PAGE_TABLE_ENTRIES>;

std::uint8_t *g_mem;
std::uint32_t g_size;
/* a second block of guest memory (a32dyn_extend), not next to the first */
std::atomic<std::uint8_t *> g_mem2{nullptr};
std::uint32_t g_base2, g_size2;
a32dyn_svc_fn g_svc;
/* Linux's kernel user helpers, the page at 0xffff0000 every 32-bit ARM process has: ARMv5 code (armeabi) has no
 * atomic instructions, so gnustl, gabi++ and bionic's own atomics call __kuser_cmpxchg (0xffff0fc0) and friends there.
 * Without the page every atomic of an armeabi game (Cartoon Wars: Blade, Flick Tennis) jumped into nothing. The
 * routines are the kernel's own ARMv7 ones (ldrex/strex under the shared exclusive monitor), assembled:
 *   0xf60 __kuser_cmpxchg64(&old, &new, ptr)  0xfa0 __kuser_memory_barrier  0xfc0 __kuser_cmpxchg(old, new, ptr)
 *   0xfe0 __kuser_get_tls                     0xffc __kuser_helper_version = 5 */
constexpr std::uint32_t kKuser = 0xffff0000u;
alignas(4096) std::uint8_t g_kuser[4096];
const std::uint32_t k_kuser_code[] = {
    0xe92d00f0, 0xe1c040d0, 0xe1c160d0, 0xf57ff05b, 0xe1b20f9f, 0xe0303004, 0x00313005, 0x01a23f96, 0x03330001,
    0x0afffff9, 0xf57ff05b, 0xe2730000, 0xe8bd00f0, 0xe12fff1e, 0x00000000, 0x00000000, 0xf57ff05b, 0xe12fff1e,
    0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0xf57ff05b, 0xe1923f9f, 0xe0533000,
    0x01823f91, 0x03330001, 0x0afffffa, 0xe2730000, 0xeaffffef, 0xee1d0f70, 0xe12fff1e, 0x00000000, 0x00000000,
    0x00000000, 0x00000000, 0x00000000, 0x00000005,
};
PageTable *g_pt;
ExclusiveMonitor *g_monitor;
std::atomic<std::size_t> g_next_id{0};
std::atomic<bool> g_broken{false};
std::atomic<std::size_t> g_made{0};     /* Jits made so far */
std::once_flag g_once;
/* Bumped when the guest space is reset for another game (husk_native_unload): a Jit compiled for the old game's code
 * clears its cache before it runs again. */
std::atomic<unsigned> g_gen{0};
/* Processor ids of Jits whose thread ended, for the next thread: games started one after another in a session would
 * otherwise use up the exclusive monitor's kMaxJits slots. */
std::mutex g_ids_lk;
std::vector<std::size_t> g_free_ids;
/* Every Jit made, by id, so a game being ended can stop all of them (a32dyn_halt_all); and whether one is ending. */
struct Env;
std::atomic<Env *> g_envs[kMaxJits];
std::atomic<bool> g_quit{false};

class HuskCoproc;

struct Env final : A32::UserCallbacks {
    std::unique_ptr<A32::Jit> jit;
    std::shared_ptr<HuskCoproc> cp;     /* its thread ID registers, cleared for each thread that takes it */
    a32dyn_cpu *cpu = nullptr;
    std::size_t id = 0;
    unsigned gen = 0;
    std::size_t cache = 0;          /* the size of its code cache */
    std::uint64_t filled_at = 0;    /* when its cache last filled (ms), 0 = never */
    unsigned fills = 0;
    bool pending = false;           /* its cache is full and the run has been asked to stop for it */
    bool grow = false;              /* ... to move to a bigger cache (a32dyn_run does it) */
    ~Env()
    {
        if (id < kMaxJits) { Env *me = this; g_envs[id].compare_exchange_strong(me, nullptr); }
        jit.reset();
        std::lock_guard<std::mutex> g(g_ids_lk);
        g_free_ids.push_back(id);
    }
    bool done = false;
    int warned = 0;

    std::uint8_t *at(std::uint32_t a, std::uint32_t n)
    {
        if ((std::uint64_t)a + n <= g_size) return g_mem + a;
        if (std::uint8_t *m2 = g_mem2.load(std::memory_order_acquire); m2 && a >= g_base2 && (std::uint64_t)(a - g_base2) + n <= g_size2)
            return m2 + (a - g_base2);
        if (a >= kKuser && (std::uint64_t)a + n <= (std::uint64_t)kKuser + sizeof(g_kuser)) return g_kuser + (a - kKuser);
        return nullptr;
    }
    void bad(const char *what, std::uint32_t a)
    {
        if (warned++ < 8)
            tl_log_line("a32dyn: %s of unmapped %#x (pc %#x)", what, a, jit ? jit->Regs()[15] : 0u);
    }
    template <class T> T rd(std::uint32_t a)
    {
        T v{};
        if (std::uint8_t *q = at(a, sizeof(T))) std::memcpy(&v, q, sizeof(T));
        else bad("read", a);
        return v;
    }
    template <class T> void wr(std::uint32_t a, T v)
    {
        if (std::uint8_t *q = at(a, sizeof(T))) std::memcpy(q, &v, sizeof(T));
        else bad("write", a);
    }
    template <class T> bool cas(std::uint32_t a, T v, T expected)
    {
        std::uint8_t *q = at(a, sizeof(T));
        if (!q) { bad("exclusive write", a); return false; }
        return __atomic_compare_exchange_n(reinterpret_cast<T *>(q), &expected, v, false,
                                           __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
    }
    void stop()
    {
        done = true;
        jit->HaltExecution(HaltReason::UserDefined1);
    }

    /* Code fetched from a run of zero words: a jump into empty memory. 0x00000000 is "andeq r0, r0, r0" in ARM and
     * "movs r0, r0" twice in Thumb, so the translator never reaches the end of the block: it grew without limit (Football
     * Heroes Online's card screen, after a call through a freed object: +370 MiB in seconds and a thread stuck for good
     * in Dynarmic's IR passes on the chain of identities). Real code has no 64 zero words in a row; past that the fetch
     * fails, and ExceptionRaised treats the jump like a call through a NULL pointer. */
    std::uint32_t zrun = 0, zlast = 0, zfault = 0;
    std::optional<std::uint32_t> MemoryReadCode(A32::VAddr a) override
    {
        std::uint8_t *q = at(a, 4);
        if (!q) { bad("instruction fetch", a); return std::nullopt; }
        std::uint32_t v;
        std::memcpy(&v, q, 4);
        if (v != 0) { zrun = 0; return v; }
        zrun = (zrun && a >= zlast && a - zlast <= 4) ? zrun + 1 : 1;
        zlast = a;
        if (zrun > 64) { zfault = a; zrun = 0; return std::nullopt; }
        return v;
    }
    std::uint8_t MemoryRead8(A32::VAddr a) override { return rd<std::uint8_t>(a); }
    std::uint16_t MemoryRead16(A32::VAddr a) override { return rd<std::uint16_t>(a); }
    std::uint32_t MemoryRead32(A32::VAddr a) override { return rd<std::uint32_t>(a); }
    std::uint64_t MemoryRead64(A32::VAddr a) override { return rd<std::uint64_t>(a); }
    void MemoryWrite8(A32::VAddr a, std::uint8_t v) override { wr(a, v); }
    void MemoryWrite16(A32::VAddr a, std::uint16_t v) override { wr(a, v); }
    void MemoryWrite32(A32::VAddr a, std::uint32_t v) override { wr(a, v); }
    void MemoryWrite64(A32::VAddr a, std::uint64_t v) override { wr(a, v); }
    bool MemoryWriteExclusive8(A32::VAddr a, std::uint8_t v, std::uint8_t e) override { return cas(a, v, e); }
    bool MemoryWriteExclusive16(A32::VAddr a, std::uint16_t v, std::uint16_t e) override { return cas(a, v, e); }
    bool MemoryWriteExclusive32(A32::VAddr a, std::uint32_t v, std::uint32_t e) override { return cas(a, v, e); }
    bool MemoryWriteExclusive64(A32::VAddr a, std::uint64_t v, std::uint64_t e) override { return cas(a, v, e); }

    void InterpreterFallback(A32::VAddr pc, std::size_t n) override
    {
        tl_log_line("a32dyn: Dynarmic cannot translate %zu instruction(s) at %#x", n, pc);
        stop();
    }

    void CallSVC(std::uint32_t swi) override
    {
        auto &R = jit->Regs();
        for (int i = 0; i < 16; i++) cpu->r[i] = R[i];
        cpu->cpsr = jit->Cpsr();
        auto &X = jit->ExtRegs();   /* d0-d15, so setjmp/longjmp and the soft-float bridges see them */
        for (int i = 0; i < 16; i++) cpu->d[i] = (std::uint64_t)X[2 * i] | ((std::uint64_t)X[2 * i + 1] << 32);
        bool end = g_svc ? g_svc(swi) : true;
        for (int i = 0; i < 15; i++) R[i] = cpu->r[i];
        for (int i = 0; i < 16; i++) { X[2 * i] = (std::uint32_t)cpu->d[i]; X[2 * i + 1] = (std::uint32_t)(cpu->d[i] >> 32); }
        if (end) stop();
    }

    void ExceptionRaised(A32::VAddr pc, A32::Exception e) override
    {
        /* A call through a NULL function pointer (pc in the first page, a return address in lr): the call returns 0 to its
         * caller instead of stopping the thread for good. On Android the app would crash; here the thread froze, and the
         * game with it (Football Heroes Online's store: a player sprite's freed animation object, vtable slot 0). */
        {
            std::uint32_t lr = jit->Regs()[14];
            bool empty = zfault && pc == zfault;     /* past a run of zero words: see MemoryReadCode */
            if (empty) {
                zfault = 0;
                static std::atomic<unsigned> n_empty{0};
                unsigned k = n_empty.fetch_add(1);
                if (k < 8 || k % 1000 == 0)
                    tl_log_line("a32dyn: a jump into empty memory (zero words up to %#x, lr %#x)%s (%u so far)", pc, lr,
                                lr >= 0x1000 ? ": it returns 0 to the caller" : ": no caller to return to", k + 1);
            }
            if ((pc < 0x1000 || empty) && lr >= 0x1000) {
                static std::atomic<unsigned> n_null{0};
                unsigned k = n_null.fetch_add(1);
                if (k < 8 || k % 1000 == 0)
                    tl_log_line("a32dyn: a call through a NULL function pointer from %#x (lr %#x): it returns 0 to the caller (%u so far)", lr - 4, lr, k + 1);
                jit->Regs()[0] = 0;
                std::uint32_t cpsr = jit->Cpsr();
                if (lr & 1) cpsr |= 1u << 5; else cpsr &= ~(1u << 5);
                jit->SetCpsr(cpsr);
                jit->Regs()[15] = lr & ~1u;
                return;
            }
        }
        /* a thread that faults every frame would fill the log: the first 8 in full, then one line per 2000 */
        static std::atomic<unsigned> n_faults{0};
        unsigned n = n_faults.fetch_add(1);
        if (n >= 8) {
            if (n % 2000 == 0) tl_log_line("a32dyn: %u guest exceptions so far (latest %d at %#x, lr %#x)", n + 1, (int)e, pc, jit->Regs()[14]);
            stop();
            return;
        }
        tl_log_line("a32dyn: guest exception %d at %#x (lr %#x)", (int)e, pc, jit->Regs()[14]);
        {
            std::uint32_t r[16];
            for (int i = 0; i < 16; i++) r[i] = jit->Regs()[i];
            r[15] = pc;
            tl_a32_fault_report("guest fault", r);
        }
        stop();
    }

    void AddTicks(std::uint64_t) override {}
    std::uint64_t GetTicksRemaining() override { return 0x7fffffff; }
};

/*
 * Coprocessors 14 and 15, for what user code reaches through them. Without one, Dynarmic stops on an assertion that
 * takes the whole app down; OpenSSL's start-up does exactly that, reading the generic timer (MRRC p15, c14) to see if it
 * may. Here: the timer counts (the iPhone's 24 MHz clock, the rate ARM's generic timer has on it), CNTFRQ says so, the
 * thread ID registers hold what is stored in them, and anything else reads 0 and ignores writes (cache and barrier
 * operations that ARMv6 code issues through c7, performance counters).
 */
class HuskCoproc final : public A32::Coprocessor {
    using R = A32::CoprocReg;
    std::uint32_t zero[2] = {0, 0}, sink[2] = {0, 0}, tpidrurw = 0, tpidruro = 0, cntfrq = 24000000;
    static std::uint64_t counter(void *, std::uint32_t, std::uint32_t) { return mach_absolute_time(); }
    static std::uint64_t nothing(void *, std::uint32_t, std::uint32_t) { return 0; }
    static Callback none() { return Callback{nothing, std::nullopt}; }

public:
    void new_thread() { tpidrurw = 0; }      /* a reused Jit's next thread starts with its own, as a new one did */
    void take(const HuskCoproc &o) { tpidrurw = o.tpidrurw; tpidruro = o.tpidruro; }   /* the thread moves to this Jit */
    std::optional<Callback> CompileInternalOperation(bool, unsigned, R, R, R, unsigned) override { return none(); }
    CallbackOrAccessOneWord CompileSendOneWord(bool two, unsigned opc1, R CRn, R CRm, unsigned opc2) override
    {
        if (!two && opc1 == 0 && CRn == R::C13 && CRm == R::C0 && opc2 == 2) return &tpidrurw;
        return &sink[0];
    }
    CallbackOrAccessTwoWords CompileSendTwoWords(bool, unsigned, R) override { return std::array<std::uint32_t *, 2>{&sink[0], &sink[1]}; }
    CallbackOrAccessOneWord CompileGetOneWord(bool two, unsigned opc1, R CRn, R CRm, unsigned opc2) override
    {
        if (!two && opc1 == 0 && CRn == R::C13 && CRm == R::C0 && opc2 == 2) return &tpidrurw;
        if (!two && opc1 == 0 && CRn == R::C13 && CRm == R::C0 && opc2 == 3) return &tpidruro;
        if (!two && opc1 == 0 && CRn == R::C14 && CRm == R::C0 && opc2 == 0) return &cntfrq;
        return &zero[0];
    }
    CallbackOrAccessTwoWords CompileGetTwoWords(bool two, unsigned opc, R CRm) override
    {
        if (!two && CRm == R::C14 && opc <= 1) return Callback{counter, std::nullopt};   /* CNTPCT, CNTVCT */
        return std::array<std::uint32_t *, 2>{&zero[0], &zero[1]};
    }
    std::optional<Callback> CompileLoadWords(bool, bool, R, std::optional<std::uint8_t>) override { return none(); }
    std::optional<Callback> CompileStoreWords(bool, bool, R, std::optional<std::uint8_t>) override { return none(); }
};

/* A thread's Jits outlive it. Each holds 24 MiB of the JIT region, which tl_xmem_alloc only ever hands out, so a game that
 * starts and ends threads all the time used the region up: Football Heroes Online made 14 Jits in its first minute (336 MiB,
 * where the region can be as small as 352 MiB, and Android's own libraries are in it too). The next Jit then could not be made
 * and every guest thread stopped. A thread's Jits wait here for the next thread instead (never freed: a thread may end
 * while the process does). */
std::mutex g_idle_lk;
std::vector<std::unique_ptr<Env>> *g_idle = new std::vector<std::unique_ptr<Env>>;

struct Pool {
    std::vector<std::unique_ptr<Env>> v;
    ~Pool()
    {
        std::lock_guard<std::mutex> g(g_idle_lk);
        for (auto &e : v) if (e) g_idle->push_back(std::move(e));
    }
};
thread_local Pool t_pool;
thread_local std::size_t t_depth;
thread_local Env *t_running;        /* the Env whose Jit this thread is inside (innermost), for husk_dynarmic_cache_full */

std::uint64_t now_ms()
{
    return (std::uint64_t)std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now().time_since_epoch()).count();
}

/* A new Jit with a code cache of the given size, or nothing (no processor id left, or no JIT memory). */
std::unique_ptr<Env> make_env(std::size_t cache, bool *no_memory)
{
    if (no_memory) *no_memory = false;
    std::size_t id = kMaxJits;
    {
        std::lock_guard<std::mutex> g(g_ids_lk);
        if (!g_free_ids.empty()) { id = g_free_ids.back(); g_free_ids.pop_back(); }
    }
    if (id == kMaxJits) id = g_next_id.fetch_add(1);
    if (id >= kMaxJits) {
        tl_log_line("a32dyn: more than %zu guest call stacks at once", kMaxJits);
        return nullptr;
    }
    auto e = std::make_unique<Env>();
    e->id = id;
    e->gen = g_gen.load();
    e->cache = cache;
    A32::UserConfig conf;
    conf.callbacks = e.get();
    conf.processor_id = id;
    conf.global_monitor = g_monitor;
    conf.page_table = g_pt;
    conf.arch_version = A32::ArchVersion::v7;
    conf.define_unpredictable_behaviour = true;
    conf.enable_cycle_counting = false;
    conf.code_cache_size = cache;
    {
        /* one per Jit: the thread ID registers are per thread, and the code compiled for them holds their address */
        auto cp = std::make_shared<HuskCoproc>();
        conf.coprocessors[14] = cp;
        conf.coprocessors[15] = cp;
        e->cp = cp;
    }
    try {
        e->jit = std::make_unique<A32::Jit>(conf);
    } catch (...) {
        if (no_memory) *no_memory = true;
        return nullptr;             /* ~Env gives the id back */
    }
    g_envs[id].store(e.get());
    g_made.fetch_add(1);
    return e;
}

/* The Jit at this depth of the calling thread filled its cache twice in a short time: one with a bigger cache takes its
 * place, and carries on from the same registers when the guest call is under way (live). The old one goes to the idle
 * pool for a thread with less code. When there is no room for a bigger one, the old one starts over, as before. */
Env *grown(Env *old, std::size_t depth, bool live)
{
    old->grow = false;
    old->jit->ClearHalt(HaltReason::UserDefined2);
    std::size_t want = old->cache * 4 > kCodeCacheMax ? kCodeCacheMax : old->cache * 4;
    std::size_t size = tl_xmem_size(), used = tl_xmem_used(), room = size > used ? size - used : 0;
    while (want > old->cache && want + kRegionReserve > room) want /= 2;
    std::unique_ptr<Env> n;
    if (want > old->cache && depth < t_pool.v.size() && t_pool.v[depth].get() == old) n = make_env(want, nullptr);
    if (!n) {
        tl_log_line("a32dyn: Jit %zu: no room for a bigger code cache than its %zu MiB (%zu of %zu MiB of the JIT region used): starting it over",
                    old->id, old->cache >> 20, used >> 20, size >> 20);
        old->jit->ClearCache();
        return old;
    }
    n->cpu = old->cpu;
    n->gen = old->gen;
    n->cp->take(*old->cp);
    if (live) {
        n->jit->Regs() = old->jit->Regs();
        n->jit->ExtRegs() = old->jit->ExtRegs();
        n->jit->SetCpsr(old->jit->Cpsr());
        n->jit->SetFpscr(old->jit->Fpscr());
    }
    tl_log_line("a32dyn: Jit %zu (thread depth %zu) takes over from Jit %zu with a %zu MiB code cache, was %zu MiB (%zu of %zu MiB of the JIT region used)",
                n->id, depth, old->id, n->cache >> 20, old->cache >> 20, tl_xmem_used() >> 20, size >> 20);
    std::unique_ptr<Env> o = std::move(t_pool.v[depth]);
    t_pool.v[depth] = std::move(n);
    o->cpu = nullptr;
    o->done = false;
    o->pending = false;
    o->filled_at = 0;
    o->jit->ClearCache();           /* empty for the thread that takes it next (done as its next run begins) */
    {
        std::lock_guard<std::mutex> g(g_idle_lk);
        g_idle->push_back(std::move(o));
    }
    return t_pool.v[depth].get();
}

Env *env_for_depth(std::size_t depth)
{
    while (t_pool.v.size() <= depth) {
        std::unique_ptr<Env> old;
        {
            std::lock_guard<std::mutex> g(g_idle_lk);
            if (!g_idle->empty()) { old = std::move(g_idle->back()); g_idle->pop_back(); }
        }
        if (old) {                  /* a Jit an ended thread left: its code still fits (a new game clears it in a32dyn_run) */
            old->cp->new_thread();
            old->jit->ClearExclusiveState();
            tl_log_line("a32dyn: Jit %zu reused (thread depth %zu)", old->id, t_pool.v.size());
            t_pool.v.push_back(std::move(old));
            continue;
        }
        /* The JIT region is shared by every Jit and never given back. A game with many threads (MinoMonsters 2 had eight
         * Jits, 192 MiB) can leave less than a full cache for the next one: that one gets a smaller cache rather than
         * none (it grows later if it needs to, see grown). Before, the failure marked Dynarmic broken for every thread,
         * and the interpreter they fell back to has no VFP: the game stopped drawing. */
        bool no_memory = false;
        std::unique_ptr<Env> e;
        for (std::size_t want = kCodeCache; !e && want >= kCodeCacheMin; want /= 2) {
            no_memory = false;
            e = make_env(want, &no_memory);
            if (!e && !no_memory) break;
            if (e && want < kCodeCache)
                tl_log_line("a32dyn: the JIT region is nearly full (%zu of %zu MiB used): Jit %zu gets a %zu MiB code cache",
                            tl_xmem_used() >> 20, tl_xmem_size() >> 20, e->id, want >> 20);
        }
        if (!e) {
            if (no_memory) {
                tl_log_line("a32dyn: could not create a Jit (no JIT memory?)");
                if (g_made.load() == 0) g_broken = true;   /* none at all: Dynarmic cannot run here */
            }
            return nullptr;
        }
        tl_log_line("a32dyn: Jit %zu ready (thread depth %zu)", e->id, t_pool.v.size());
        t_pool.v.push_back(std::move(e));
    }
    return t_pool.v[depth].get();
}

}  // namespace

/* Dynarmic, about to compile a block with less than 1 MiB of its code cache left (scripts/build_dynarmic_ios.sh puts the
 * call in AddressSpace::Emit). True: the block goes into what is left, and the run in progress has been asked to stop,
 * after which the cache is emptied (or the Jit replaced by a bigger one) before the guest goes on. Every block compiled
 * comes after a check of that request, so one more block is all that follows. False: Dynarmic empties the cache now, as
 * it always did (no Jit of ours is running, or what is left is too little to wait in). */
extern "C" bool husk_dynarmic_cache_full(const void *rx, std::size_t remaining)
{
    (void)rx;
    Env *e = t_running;
    if (!e || !e->jit || remaining < ((std::size_t)192 << 10)) return false;
    if (e->pending) return true;
    e->pending = true;
    std::uint64_t now = now_ms();
    bool again = e->filled_at != 0 && now - e->filled_at < kRefillMs;
    e->filled_at = now;
    e->fills++;
    if (again && e->cache < kCodeCacheMax) {
        e->grow = true;
        e->jit->HaltExecution(HaltReason::UserDefined2);
    } else {
        e->jit->ClearCache();       /* asks the run to stop; the cache is emptied as the run returns */
    }
    tl_log_line("a32dyn: Jit %zu's %zu MiB of translated code is full (time %u)%s", e->id, e->cache >> 20, e->fills,
                e->grow ? ", again within two minutes: it moves to a bigger cache" : ": compiling afresh");
    return true;
}

/* ------------------------------------------------------------------ C API */

extern "C" void a32dyn_init(std::uint8_t *mem, std::uint32_t size, a32dyn_svc_fn svc)
{
    std::call_once(g_once, [&] {
        g_mem = mem;
        g_size = size;
        g_svc = svc;
        g_pt = new PageTable{};
        for (std::uint32_t p = 0; p < size / kPage; p++) (*g_pt)[p] = mem + (std::size_t)p * kPage;
        std::memcpy(g_kuser + 0xf60, k_kuser_code, sizeof(k_kuser_code));
        (*g_pt)[kKuser / kPage] = g_kuser;
        g_monitor = new ExclusiveMonitor(kMaxJits);
        tl_log_line("a32dyn: Dynarmic for 32-bit code, guest memory %u MiB", size >> 20);
    });
}

extern "C" void a32dyn_extend(std::uint8_t *mem, std::uint32_t va, std::uint32_t size)
{
    if (!g_pt || !mem || (va % kPage) || (std::uint64_t)va + size > ((std::uint64_t)1 << 32)) return;
    g_base2 = va;
    g_size2 = size;
    g_mem2.store(mem, std::memory_order_release);
    for (std::uint32_t p = 0; p < size / kPage; p++) (*g_pt)[va / kPage + p] = mem + (std::size_t)p * kPage;
    tl_log_line("a32dyn: guest memory extended by %u MiB at %#x", size >> 20, va);
}

extern "C" void a32dyn_new_session(void)
{
    g_gen.fetch_add(1);
}

/* A game is being ended (on) or another may start (off). While on, every Jit is asked to stop where it is (a guest thread
 * that loops without calling an import never reaches the place where it would be told), and a run so stopped ends. */
extern "C" void a32dyn_set_quit(bool on)
{
    g_quit.store(on);
}
extern "C" void a32dyn_halt_all(void)
{
    for (std::size_t i = 0; i < kMaxJits; i++)
        if (Env *e = g_envs[i].load(); e && e->jit) e->jit->HaltExecution(HaltReason::UserDefined3);
}

extern "C" bool a32dyn_ready(void)
{
    return g_mem && !g_broken;
}

extern "C" bool a32dyn_run(a32dyn_cpu *cpu)
{
    if (!a32dyn_ready()) return false;
    Env *e = env_for_depth(t_depth);
    if (!e) return false;
    if (e->grow) e = grown(e, t_depth, false);      /* its last call ended as its cache filled */
    if (unsigned g = g_gen.load(); e->gen != g) { e->jit->ClearCache(); e->jit->Reset(); e->gen = g; e->filled_at = 0; }

    {
        auto &R = e->jit->Regs();
        for (int i = 0; i < 16; i++) R[i] = cpu->r[i];
        R[15] &= ~1u;
    }
    e->jit->SetCpsr((cpu->cpsr & 0xF0000020u) | 0x10u); /* user mode; NZCV and T from the caller */
    e->jit->SetFpscr(cpu->fpscr);
    {
        auto &X = e->jit->ExtRegs();
        for (int i = 0; i < 16; i++) { X[2 * i] = (std::uint32_t)cpu->d[i]; X[2 * i + 1] = (std::uint32_t)(cpu->d[i] >> 32); }
    }
    e->cpu = cpu;
    e->done = false;
    e->jit->ClearHalt(HaltReason::UserDefined1);
    e->jit->ClearHalt(HaltReason::UserDefined3);     /* a halt from an ended game's stop */

    const std::size_t depth = t_depth;
    t_depth++;
    for (;;) {
        Env *outer = t_running;
        t_running = e;
        HaltReason hr = e->jit->Run();
        t_running = outer;
        e->pending = false;         /* a full cache was emptied as the run returned, or grow is set */
        if (e->done) break;
        if (e->grow) { e = grown(e, depth, true); continue; }
        if ((std::uint32_t)hr & (std::uint32_t)HaltReason::UserDefined3) {
            if (g_quit.load()) break;               /* the game is being ended: this call is over */
            e->jit->ClearHalt(HaltReason::UserDefined3);
            if (!((std::uint32_t)hr & ~(std::uint32_t)HaltReason::UserDefined3)) continue;
        }
        if ((std::uint32_t)hr & ((std::uint32_t)HaltReason::CacheInvalidation | (std::uint32_t)HaltReason::UserDefined2)) continue;
        tl_log_line("a32dyn: guest stopped (reason %#x) at pc %#x", (unsigned)hr, e->jit->Regs()[15]);
        break;
    }
    t_depth--;

    auto &R = e->jit->Regs();
    for (int i = 0; i < 16; i++) cpu->r[i] = R[i];
    cpu->cpsr = e->jit->Cpsr();
    cpu->fpscr = e->jit->Fpscr();
    {
        auto &X = e->jit->ExtRegs();
        for (int i = 0; i < 16; i++) cpu->d[i] = (std::uint64_t)X[2 * i] | ((std::uint64_t)X[2 * i + 1] << 32);
    }
    e->cpu = nullptr;
    return true;
}
