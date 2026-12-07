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
 */
#include <array>
#include <atomic>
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
constexpr std::uint32_t kPage = 4096;

using PageTable = std::array<std::uint8_t *, A32::UserConfig::NUM_PAGE_TABLE_ENTRIES>;

std::uint8_t *g_mem;
std::uint32_t g_size;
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
std::once_flag g_once;
/* Bumped when the guest space is reset for another game (husk_native_unload): a Jit compiled for the old game's code
 * clears its cache before it runs again. */
std::atomic<unsigned> g_gen{0};
/* Processor ids of Jits whose thread ended, for the next thread: games started one after another in a session would
 * otherwise use up the exclusive monitor's kMaxJits slots. */
std::mutex g_ids_lk;
std::vector<std::size_t> g_free_ids;

class HuskCoproc;

struct Env final : A32::UserCallbacks {
    std::unique_ptr<A32::Jit> jit;
    std::shared_ptr<HuskCoproc> cp;     /* its thread ID registers, cleared for each thread that takes it */
    a32dyn_cpu *cpu = nullptr;
    std::size_t id = 0;
    unsigned gen = 0;
    ~Env()
    {
        jit.reset();
        std::lock_guard<std::mutex> g(g_ids_lk);
        g_free_ids.push_back(id);
    }
    bool done = false;
    int warned = 0;

    std::uint8_t *at(std::uint32_t a, std::uint32_t n)
    {
        if ((std::uint64_t)a + n <= g_size) return g_mem + a;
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

    std::optional<std::uint32_t> MemoryReadCode(A32::VAddr a) override
    {
        std::uint8_t *q = at(a, 4);
        if (!q) { bad("instruction fetch", a); return std::nullopt; }
        std::uint32_t v;
        std::memcpy(&v, q, 4);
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
        A32::UserConfig conf;
        conf.callbacks = e.get();
        conf.processor_id = id;
        conf.global_monitor = g_monitor;
        conf.page_table = g_pt;
        conf.arch_version = A32::ArchVersion::v7;
        conf.define_unpredictable_behaviour = true;
        conf.enable_cycle_counting = false;
        conf.code_cache_size = kCodeCache;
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
            tl_log_line("a32dyn: could not create a Jit (no JIT memory?)");
            g_broken = true;
            return nullptr;
        }
        tl_log_line("a32dyn: Jit %zu ready (thread depth %zu)", id, t_pool.v.size());
        t_pool.v.push_back(std::move(e));
    }
    return t_pool.v[depth].get();
}

}  // namespace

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

extern "C" void a32dyn_new_session(void)
{
    g_gen.fetch_add(1);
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
    if (unsigned g = g_gen.load(); e->gen != g) { e->jit->ClearCache(); e->jit->Reset(); e->gen = g; }

    auto &R = e->jit->Regs();
    for (int i = 0; i < 16; i++) R[i] = cpu->r[i];
    R[15] &= ~1u;
    e->jit->SetCpsr((cpu->cpsr & 0xF0000020u) | 0x10u); /* user mode; NZCV and T from the caller */
    e->jit->SetFpscr(cpu->fpscr);
    {
        auto &X = e->jit->ExtRegs();
        for (int i = 0; i < 16; i++) { X[2 * i] = (std::uint32_t)cpu->d[i]; X[2 * i + 1] = (std::uint32_t)(cpu->d[i] >> 32); }
    }
    e->cpu = cpu;
    e->done = false;
    e->jit->ClearHalt(HaltReason::UserDefined1);

    t_depth++;
    for (;;) {
        HaltReason hr = e->jit->Run();
        if (e->done) break;
        if ((std::uint32_t)hr & (std::uint32_t)HaltReason::CacheInvalidation) continue;
        tl_log_line("a32dyn: guest stopped (reason %#x) at pc %#x", (unsigned)hr, R[15]);
        break;
    }
    t_depth--;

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
