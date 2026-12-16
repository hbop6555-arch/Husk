/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * ARM32 → AArch64 translation. Guest code lives in a 32-bit address space; the
 * JIT region holds AArch64 that implements it. See husk-tl-arm32.h.
 */
#define _DARWIN_C_SOURCE
#include "husk-tl-arm32.h"

#include <inttypes.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <ctype.h>
#include <fcntl.h>
#include <signal.h>
#include <unistd.h>
#if defined(__APPLE__)
#include <mach/mach.h>
#include <mach/thread_info.h>
#include <mach-o/dyld.h>
#include <mach-o/loader.h>
#endif

#include "husk-tl-bionic.h"
#include "husk-tl-dvm-internal.h"
#include "husk-tl-internal.h"
#include "husk-tl-jni.h"
#include "husk-tl-jni-internal.h"
#include "husk-tl-ld.h"
#include "husk-tl-xmem.h"
#include "husk-tl-arm32-dyn.h"
#include "husk-tl-arm32-x.h"
#include "husk-tl-gc.h"

void *tl_nwindow_get(void);
void husk_release_unused_compressed_heap(void);   /* husk-tl-bionic-io.c */

#define A32_TAG  0xA320000000000000ull
#define GSIZE    (256u << 20)
#define GHEAP    0x00100000u
#define GSTACK   (GSIZE - 0x20000u)
#define IMP_BASE 0x0F000000u
#define IMP_SLOT 16u
#define JNI_ENV  0x0F800000u
#define JNI_VM   0x0F810000u
#define SENTINEL 0x0FFF0000u
/* A second stretch of heap above the first 256 MiB, a block of its own made when the first is used up (Batman: Arkham City
 * Lockdown ended itself as "low on memory" once 239 MiB were handed out). Made only when needed: it is address space, and a
 * sideloaded Husk has about 8 GiB of that. Guest addresses in it are GHI_BASE up; nothing straddles the two blocks. */
#define GHI_BASE 0x10000000u
#define GHI_SIZE (512u << 20)
#define MAX_IMP  1024
/* Slots past the imports: the JavaVM's functions (VM_SLOT + vtable index 3..7) and the JNIEnv's
 * (JNI_SLOT + vtable index). They used to start at 199/200, inside the import range, so a library
 * with more than 199 imports had its imports answered as JNI calls. */
#define VM_SLOT    2040u
#define JNI_SLOT   2048u
#define N_SLOTS    (JNI_SLOT + 256u)
/* Every slot holds "svc #(SVC_IMPORT | slot); bx lr", and SENTINEL holds "svc #SVC_RETURN", so code
 * running on Dynarmic traps into dyn_svc. The interpreter recognises the same slots by address. */
#define SVC_IMPORT 0x800000u
#define SVC_RETURN 0xFFFFFFu

enum { R_SP = 13, R_LR = 14, R_PC = 15 };

typedef a32dyn_cpu a32_cpu;   /* NZCV in cpsr 31..28, T in bit 5; the layout husk-tl-arm32-dyn.cpp syncs */

static uint8_t *Gmem;
static size_t Gcap;
static uint32_t Gheap;
static uint8_t *_Atomic Ghi;        /* the second stretch's block, NULL until it is needed */
static uint32_t Ghi_top;            /* the next free address in it (Gtab_lk) */
static bool Ghi_failed;
/* One register file per host thread: on Dynarmic guest threads run at once. */
static _Thread_local a32_cpu CPU;
static pthread_mutex_t Glk = PTHREAD_MUTEX_INITIALIZER;
static _Thread_local int Gdepth;
static _Thread_local int Gunk;
static _Thread_local uint8_t ITn, ITcond, ITmask;
static int Gnimp;
static void *Gimp_fn[MAX_IMP];
static char Gimp_name[MAX_IMP][96];
/* kind 1: an a32x_fn from husk-tl-arm32-libc.c, called with the registers and Gimp_data */
static uint8_t Gimp_kind[MAX_IMP];
static void *Gimp_data[MAX_IMP];
static bool Gused;
/* Ending a game in this session (Switch Without Closing Husk; tl_a32_end_game): while Gquit is set, a thread at an import leaves
 * guest code there (the import is not run; its call into the guest returns 0), no call into the guest starts, and every Jit is
 * asked to stop. Gin_guest counts the calls into guest code under way on all threads. */
static atomic_int Gquit, Gin_guest;
bool tl_a32_quitting(void) { return atomic_load_explicit(&Gquit, memory_order_relaxed) != 0; }
static int nM;
static bool Gue3;       /* a mapped library is Unreal Engine 3's (its texture handling is in husk-tl-arm32-libc.c) */
bool tl_a32_ue3(void) { return Gue3; }
#define NHPTR 16384
static void *Hptr[NHPTR];
static int nHptr = 1;
/* The guest heap, handle and host-pointer tables, shared by guest threads running at once. */
static pthread_mutex_t Gtab_lk = PTHREAD_MUTEX_INITIALIZER;

/* JNI references the guest holds: a small number per Java object. Found by pointer through a hash; a global
 * reference is pinned, a deleted local one is reused, and when all are taken the oldest unpinned one goes. */
#define NHAND 65536
#define HMAP  131072
#define HTOMB ((jobj *)(uintptr_t)1)
static jobj *Ghand[NHAND];
static uint8_t Gpin[NHAND];
static int Gnhand = 1;
static uint32_t Gfree_h[NHAND];
static int nGfree;
static jobj *Hkey[HMAP];
static uint32_t Hval[HMAP];
static _Thread_local uint32_t Glast_r1;   /* r1 after a32_call_inner: the high word of a long or double */

static uint8_t *host(uint32_t va)
{
    if (Gmem && va < Gcap) return Gmem + va;
    if (va - GHI_BASE < GHI_SIZE) { uint8_t *hi = atomic_load_explicit(&Ghi, memory_order_acquire); if (hi) return hi + (va - GHI_BASE); }
    return NULL;
}
/* A host pointer into guest memory as its guest address (0 when it is not one). */
uint32_t tl_a32_guest_of(const void *p)
{
    uintptr_t a = (uintptr_t)p;
    if (Gmem && a >= (uintptr_t)Gmem && a < (uintptr_t)Gmem + Gcap) return (uint32_t)(a - (uintptr_t)Gmem);
    uint8_t *hi = atomic_load_explicit(&Ghi, memory_order_acquire);
    if (hi && a >= (uintptr_t)hi && a < (uintptr_t)hi + GHI_SIZE) return GHI_BASE + (uint32_t)(a - (uintptr_t)hi);
    return 0;
}
static bool sp_ok(uint32_t sp) { return (sp >= GHEAP && sp <= GSTACK) || sp - GHI_BASE <= GHI_SIZE; }

static uint32_t halloc(uint32_t n)
{
    n = (n + 15u) & ~15u;
    uint32_t p = 0;
    pthread_mutex_lock(&Gtab_lk);
    if (Gheap + n < IMP_BASE) { p = Gheap; Gheap += n; }
    else if (Gmem && n <= GHI_SIZE) {
        if (!Ghi && !Ghi_failed) {
            uint8_t *hi = calloc(1, GHI_SIZE);       /* zero pages, taken as they are touched */
            if (hi) {
                a32dyn_extend(hi, GHI_BASE, GHI_SIZE);
                Ghi_top = GHI_BASE;
                atomic_store_explicit(&Ghi, hi, memory_order_release);
                tl_log_line("a32: the first %u MiB of guest heap are used up: a second stretch of %u MiB at %#x",
                            (IMP_BASE - GHEAP) >> 20, GHI_SIZE >> 20, GHI_BASE);
            } else {
                Ghi_failed = true;
                tl_log_line("a32: no host memory for a second stretch of guest heap");
            }
        }
        if (Ghi && n <= GHI_BASE + GHI_SIZE - Ghi_top) { p = Ghi_top; Ghi_top += n; }
    }
    pthread_mutex_unlock(&Gtab_lk);
    return p;
}

static uint32_t hslot(const jobj *o)
{
    uint64_t x = (uint64_t)(uintptr_t)o;
    x ^= x >> 17;
    x *= 0x9E3779B97F4A7C15ull;
    return (uint32_t)(x >> 40) & (HMAP - 1);
}
static uint32_t hmap_get(const jobj *o)
{
    for (uint32_t i = hslot(o), n = 0; n < HMAP; i = (i + 1) & (HMAP - 1), n++) {
        if (!Hkey[i]) return 0;
        if (Hkey[i] == o) return Hval[i];
    }
    return 0;
}
static void hmap_put(jobj *o, uint32_t v)
{
    uint32_t tomb = UINT32_MAX;
    for (uint32_t i = hslot(o), n = 0; n < HMAP; i = (i + 1) & (HMAP - 1), n++) {
        if (Hkey[i] == o) { Hval[i] = v; return; }
        if (Hkey[i] == HTOMB && tomb == UINT32_MAX) tomb = i;
        if (!Hkey[i]) {
            uint32_t j = tomb != UINT32_MAX ? tomb : i;
            Hkey[j] = o; Hval[j] = v;
            return;
        }
    }
    if (tomb != UINT32_MAX) { Hkey[tomb] = o; Hval[tomb] = v; }
}
static void hmap_del(const jobj *o)
{
    for (uint32_t i = hslot(o), n = 0; n < HMAP; i = (i + 1) & (HMAP - 1), n++) {
        if (!Hkey[i]) return;
        if (Hkey[i] == o) { Hkey[i] = HTOMB; Hval[i] = 0; return; }
    }
}
static void drop_h_locked(uint32_t i)
{
    jobj *o = Ghand[i];
    if (!o) return;
    hmap_del(o);
    Ghand[i] = NULL;
    Gpin[i] = 0;
    tl_jni_unref(o);
}
/* The handles a native method made for strings and primitive arrays (text bitmaps' pixel arrays, file buffers): local
 * references, dropped when the method returns as on Android. Without that they stayed until the table of 65536 filled,
 * holding every pixel array a game had read (Soccer Superstars lost ~700 MB in two minutes). Objects and classes are left
 * alone: games from the Android 2.x days keep local jclass/jobject references in statics, which worked then. */
static _Thread_local uint32_t *t_loc;
static _Thread_local size_t t_nloc, t_cloc;
static void local_note(uint32_t h, const jobj *o)
{
    if (o->kind != TL_K_STRING && o->kind != TL_K_PRIM_ARRAY) return;
    if (t_nloc == t_cloc) {
        size_t nc = t_cloc ? t_cloc * 2 : 256;
        uint32_t *n = realloc(t_loc, nc * sizeof(*n));
        if (!n) return;
        t_loc = n; t_cloc = nc;
    }
    t_loc[t_nloc++] = h;
}
static void free_h(uint32_t h);
static void locals_pop(size_t mark)
{
    while (t_nloc > mark) free_h(t_loc[--t_nloc]);
}

static uint32_t to_h(jobj *o)
{
    if (!o) return 0;
    pthread_mutex_lock(&Gtab_lk);
    uint32_t i = hmap_get(o);
    if (!i) {
        if (nGfree) i = Gfree_h[--nGfree];
        else if (Gnhand < NHAND) i = (uint32_t)Gnhand++;
        else {
            static uint32_t hand = 1;
            for (int n = 0; n < NHAND; n++) {
                hand = hand % (NHAND - 1) + 1;
                if (!Gpin[hand]) break;
            }
            i = hand;
            drop_h_locked(i);
        }
        Ghand[i] = o;
        o->refs++;
        hmap_put(o, i);
        local_note(i, o);
    }
    pthread_mutex_unlock(&Gtab_lk);
    return i;
}
static jobj *from_h(uint32_t h) { return h && h < NHAND ? Ghand[h] : NULL; }
static void pin_h(uint32_t h, bool pin)
{
    if (!h || h >= NHAND) return;
    pthread_mutex_lock(&Gtab_lk);
    if (Ghand[h]) Gpin[h] = pin ? 1 : 0;
    pthread_mutex_unlock(&Gtab_lk);
}
static void free_h(uint32_t h)
{
    if (!h || h >= NHAND) return;
    pthread_mutex_lock(&Gtab_lk);
    if (Ghand[h] && !Gpin[h]) {
        drop_h_locked(h);
        if (nGfree < NHAND) Gfree_h[nGfree++] = h;
    }
    pthread_mutex_unlock(&Gtab_lk);
}

void *tl_a32_sym_tag(uint32_t va) { return va ? (void *)(uintptr_t)(A32_TAG | va) : NULL; }
bool tl_a32_is_fn(const void *p) { return p && ((uintptr_t)p >> 32) == 0xA3200000u; }
uint32_t tl_a32_va(const void *p) { return (uint32_t)(uintptr_t)p; }
bool tl_a32_active(void) { return Gused; }
uint8_t *tl_a32_host(uint32_t va) { return host(va); }
/* Each mapped library's place and its .ARM.exidx table (PT_ARM_EXIDX), for dl_unwind_find_exidx: LLVM's unwinder in
 * libc++_shared asks for the table of the library holding a pc when a C++ exception is thrown (Football Heroes Online). */
#define MAX_MODS 64
static struct { uint32_t lo, hi, exidx, exidx_n; } Gmods[MAX_MODS];
static int nGmods;
uint32_t tl_a32_find_exidx(uint32_t pc, uint32_t *count)
{
    for (int i = 0; i < nGmods; i++)
        if (pc >= Gmods[i].lo && pc < Gmods[i].hi) { if (count) *count = Gmods[i].exidx_n; return Gmods[i].exidx; }
    if (count) *count = 0;
    return 0;
}
uint32_t tl_a32_alloc(uint32_t n) { return Gmem ? halloc(n) : 0; }
/* abort() from guest code says nothing about why (Football Heroes PRO: std::terminate after team select). Log the
 * caller and every stack word that points into a loaded library (module index and offset, for a disassembler), and any
 * C++ type_info near them, whose name string tells which exception was thrown. */
static int mod_of(uint32_t va) { for (int i = 0; i < nGmods; i++) if (va >= Gmods[i].lo && va < Gmods[i].hi) return i; return -1; }
static const char *typeinfo_name(uint32_t ti)
{
    uint8_t *w = host(ti + 4);
    if (!w) return NULL;
    uint32_t np; memcpy(&np, w, 4);
    if (mod_of(np) < 0) return NULL;
    const char *n = (const char *)host(np);
    if (!n || !(isdigit((unsigned char)n[0]) || n[0] == 'N' || n[0] == 'S')) return NULL;
    int k = 0;
    while (k < 96 && n[k] && isgraph((unsigned char)n[k])) k++;
    return (k >= 3 && k < 96 && !n[k]) ? n : NULL;
}
void tl_a32_abort_report(const uint32_t *r)
{
    int lm = mod_of(r[14]);
    tl_log_line("a32: abort from lr %#x (lib %d +%#x), r0-r3 %#x %#x %#x %#x, sp %#x", r[14], lm,
                lm >= 0 ? r[14] - Gmods[lm].lo : 0, r[0], r[1], r[2], r[3], r[13]);
    char line[512]; int len = 0, shown = 0, types = 0;
    for (uint32_t a = r[13] & ~3u, end = a + 2048; a < end && shown < 32; a += 4) {
        uint8_t *w = host(a);
        if (!w) break;
        uint32_t v; memcpy(&v, w, 4);
        int m = mod_of(v);
        if (m < 0) continue;
        const char *tn = types < 4 ? typeinfo_name(v) : NULL;
        if (tn) { types++; tl_log_line("a32:   type_info at sp+%#x: %s", a - r[13], tn); continue; }
        if (!(v & 1) && (v & 3)) continue;   /* code addresses: thumb (odd) or arm (word-aligned) */
        len += snprintf(line + len, sizeof(line) - len, " %d+%#x", m, v - Gmods[m].lo);
        if (++shown % 8 == 0 || len > 400) { tl_log_line("a32:   stack:%s", line); len = 0; }
    }
    if (len) tl_log_line("a32:   stack:%s", line);
}
uint32_t tl_a32_intern_host(void *p)
{
    if (!p) return 0;
    pthread_mutex_lock(&Gtab_lk);
    int i, freed = 0;
    for (i = 1; i < nHptr; i++) { if (Hptr[i] == p) break; if (!freed && !Hptr[i]) freed = i; }
    if (i >= nHptr) {
        if (freed) { i = freed; Hptr[i] = p; }
        else if (nHptr >= NHPTR) i = 0;
        else { i = nHptr++; Hptr[i] = p; }
    }
    pthread_mutex_unlock(&Gtab_lk);
    return (uint32_t)i;
}
/* a handle whose host object is gone (an input event finished, an asset closed): its slot can be used again */
void tl_a32_forget_host(uint32_t h)
{
    pthread_mutex_lock(&Gtab_lk);
    if (h && h < (uint32_t)nHptr) Hptr[h] = NULL;
    pthread_mutex_unlock(&Gtab_lk);
}
void *tl_a32_hostptr(uint32_t h) { return h && h < NHPTR ? Hptr[h] : NULL; }
uint32_t tl_a32_env_va(void) { return JNI_ENV; }
uint32_t tl_a32_vm_va(void) { return JNI_VM; }
uint32_t tl_a32_ref(jobj *o) { return to_h(o); }
uint32_t tl_a32_global_ref(jobj *o) { uint32_t h = to_h(o); pin_h(h, true); return h; }

void tl_a32_reset(void)
{
    /* Gheap stays where it is: the libc bridge keeps blocks (free lists, stdio, errno, tables) in what was handed out,
     * so a game started again in the same session gets fresh space after the old one's */
    Gused = false;
    Gnhand = 1;
    nGfree = 0;
    nM = 0;
    husk_gc_guest32(false);
    Gue3 = false;
    { void a32x_new_game(void); a32x_new_game(); }
    nHptr = 1;
    memset(Ghand, 0, sizeof(Ghand));
    memset(Gpin, 0, sizeof(Gpin));
    memset(Hkey, 0, sizeof(Hkey));
    memset(Hval, 0, sizeof(Hval));
    memset(Hptr, 0, sizeof(Hptr));
    memset(&CPU, 0, sizeof(CPU));
    Gunk = 0; ITn = 0;
    a32dyn_new_session();   /* no Jit runs the old game's compiled code */
    { void tl_a32_na_reset(void); tl_a32_na_reset(); }
    atomic_store(&Gquit, 0);   /* the next game may run (tl_a32_end_game) */
    a32dyn_set_quit(false);
}

bool tl_a32_is_elf(const uint8_t *f, size_t n)
{
    return f && n >= 52 && memcmp(f, "\x7f""ELF", 4) == 0 && f[4] == 1 && f[5] == 1
        && f[18] == 40 && f[19] == 0;   /* EM_ARM little-endian ELF32 */
}

/* ------------------------------------------------------------------ imports */

static uint32_t imp_va(int i) { return IMP_BASE + (uint32_t)i * IMP_SLOT; }

static uint32_t load32(uint32_t a);
static void trail_install(void);
static void store32(uint32_t a, uint32_t v);
static void store16(uint32_t a, uint32_t v);
static void store8(uint32_t a, uint32_t v);
static int32_t a32_call_inner(uint32_t pc, uint32_t r0, uint32_t r1, uint32_t r2, uint32_t r3);
static bool dyn_svc(uint32_t swi);
static uint32_t thread_stack(void);

static int intern_imp(const char *name, void *fn, int kind)
{
    (void)kind;
    for (int i = 0; i < Gnimp; i++) if (!strcmp(Gimp_name[i], name)) return i;
    if (Gnimp >= MAX_IMP) { tl_log_line("a32: import table full (%s)", name); return -1; }
    int i = Gnimp++;
    snprintf(Gimp_name[i], sizeof(Gimp_name[0]), "%s", name);
    Gimp_fn[i] = fn;
    Gimp_kind[i] = (uint8_t)kind;
    Gimp_data[i] = NULL;
    return i;
}

static void *wrap_memcpy(uint32_t d, uint32_t s, uint32_t n)
{
    uint8_t *D = host(d), *S = host(s);
    if (D && S) memcpy(D, S, n);
    return (void *)(uintptr_t)d;
}
static void *wrap_memmove(uint32_t d, uint32_t s, uint32_t n)
{
    uint8_t *D = host(d), *S = host(s);
    if (D && S) memmove(D, S, n);
    return (void *)(uintptr_t)d;
}
static void *wrap_memset(uint32_t d, uint32_t c, uint32_t n)
{
    uint8_t *D = host(d); if (D) memset(D, (int)c, n); return (void *)(uintptr_t)d;
}
static uint32_t wrap_strlen(uint32_t s) { const char *p = (const char *)host(s); return p ? (uint32_t)strlen(p) : 0; }
static int wrap_strcmp(uint32_t a, uint32_t b)
{
    const char *A = (const char *)host(a), *B = (const char *)host(b);
    return strcmp(A ? A : "", B ? B : "");
}
static uint32_t wrap_malloc(uint32_t n) { return halloc(n ? n : 1); }
static void wrap_free(uint32_t p) { (void)p; }
static uint32_t wrap_calloc(uint32_t n, uint32_t sz)
{
    uint64_t b = (uint64_t)n * sz; if (b > 0x1000000) return 0;
    uint32_t p = halloc((uint32_t)b); if (p) memset(host(p), 0, (size_t)b); return p;
}
static int wrap_memcmp(uint32_t a, uint32_t b, uint32_t n)
{
    const uint8_t *A = host(a), *B = host(b);
    return (A && B) ? memcmp(A, B, n) : 0;
}
void tl_a32_abort_report(const uint32_t *r);
static void wrap_abort(void) { tl_log_line("a32: abort()"); tl_a32_abort_report(CPU.r); CPU.r[R_PC] = SENTINEL; }
static int wrap_log(int prio, uint32_t tag, uint32_t msg)
{
    (void)prio;
    tl_log_line("a32: %s: %s", host(tag) ? (char *)host(tag) : "?", host(msg) ? (char *)host(msg) : "");
    return 0;
}
static uint32_t wrap_ok(uint32_t a, uint32_t b, uint32_t c, uint32_t d) { (void)a; (void)b; (void)c; (void)d; return 0; }
static uint32_t wrap_aeabi_atexit(uint32_t a, uint32_t b, uint32_t c, uint32_t d) { (void)a; (void)b; (void)c; (void)d; return 0; }
static uint32_t wrap_uidiv(uint32_t n, uint32_t d, uint32_t a, uint32_t b) { (void)a; (void)b; return d ? n / d : 0; }
static uint32_t wrap_uidivmod(uint32_t n, uint32_t d, uint32_t a, uint32_t b)
{
    (void)a; (void)b;
    if (!d) { CPU.r[1] = 0; return 0; }
    CPU.r[1] = n % d;
    return n / d;
}
static uint32_t wrap_idiv(uint32_t n, uint32_t d, uint32_t a, uint32_t b)
{
    (void)a; (void)b;
    if (!d) return 0;
    return (uint32_t)((int32_t)n / (int32_t)d);
}
static uint32_t wrap_idivmod(uint32_t n, uint32_t d, uint32_t a, uint32_t b)
{
    (void)a; (void)b;
    if (!d) { CPU.r[1] = 0; return 0; }
    CPU.r[1] = (uint32_t)((int32_t)n % (int32_t)d);
    return (uint32_t)((int32_t)n / (int32_t)d);
}
static uint32_t wrap_uldivmod(uint32_t nlo, uint32_t nhi, uint32_t dlo, uint32_t dhi)
{
    uint64_t n = ((uint64_t)nhi << 32) | nlo, d = ((uint64_t)dhi << 32) | dlo;
    uint64_t q = d ? n / d : 0, r = d ? n % d : 0;
    CPU.r[1] = (uint32_t)(q >> 32);
    CPU.r[2] = (uint32_t)r;
    CPU.r[3] = (uint32_t)(r >> 32);
    return (uint32_t)q;
}
static uint32_t wrap_memclr(uint32_t d, uint32_t n, uint32_t a, uint32_t b)
{
    (void)a; (void)b; wrap_memset(d, 0, n); return d;
}
static uint32_t wrap_aeabi_memset(uint32_t d, uint32_t n, uint32_t c, uint32_t a)
{
    (void)a; wrap_memset(d, c, n); return d;
}
static uint32_t wrap_strcpy(uint32_t d, uint32_t s, uint32_t a, uint32_t b)
{
    (void)a; (void)b;
    char *D = (char *)host(d); const char *S = (const char *)host(s);
    if (D && S) strcpy(D, S);
    return d;
}
static uint32_t wrap_strncpy(uint32_t d, uint32_t s, uint32_t n, uint32_t a)
{
    (void)a;
    char *D = (char *)host(d); const char *S = (const char *)host(s);
    if (D && S) strncpy(D, S, n);
    return d;
}
static uint32_t wrap_strncmp(uint32_t a, uint32_t b, uint32_t n, uint32_t x)
{
    (void)x;
    const char *A = (const char *)host(a), *B = (const char *)host(b);
    return (uint32_t)strncmp(A ? A : "", B ? B : "", n);
}
static uint32_t wrap_realloc(uint32_t p, uint32_t n, uint32_t a, uint32_t b)
{
    (void)a; (void)b; (void)p;
    return wrap_malloc(n);
}
static uint32_t wrap_pipe(uint32_t out, uint32_t a, uint32_t b, uint32_t c)
{
    (void)a; (void)b; (void)c;
    int fd[2];
    if (pipe(fd) != 0) return (uint32_t)-1;
    uint32_t *o = (uint32_t *)host(out);
    if (o) { o[0] = (uint32_t)fd[0]; o[1] = (uint32_t)fd[1]; }
    return 0;
}
static uint32_t wrap_close(uint32_t fd, uint32_t a, uint32_t b, uint32_t c)
{ (void)a; (void)b; (void)c; return (uint32_t)close((int)fd); }
static uint32_t wrap_read(uint32_t fd, uint32_t buf, uint32_t n, uint32_t a)
{
    (void)a;
    uint8_t *p = host(buf);
    return p ? (uint32_t)read((int)fd, p, n) : (uint32_t)-1;
}
static uint32_t wrap_write(uint32_t fd, uint32_t buf, uint32_t n, uint32_t a)
{
    (void)a;
    uint8_t *p = host(buf);
    return p ? (uint32_t)write((int)fd, p, n) : (uint32_t)-1;
}
static uint32_t wrap_fcntl(uint32_t fd, uint32_t cmd, uint32_t arg, uint32_t a)
{
    (void)a;
    return (uint32_t)fcntl((int)fd, (int)cmd, (long)arg);
}

typedef struct { uint32_t pc, arg; } a32_tramp;
static void *a32_thread(void *p);

static uint32_t wrap_pthread_create(uint32_t thr, uint32_t attr, uint32_t start, uint32_t arg)
{
    (void)attr;
    a32_tramp *t = calloc(1, sizeof(*t));
    t->pc = start; t->arg = arg;
    pthread_t pt;
    if (pthread_create(&pt, NULL, a32_thread, t) != 0) { free(t); return 1; }
    uint32_t id = tl_a32_intern_host((void *)pt);
    uint32_t *o = (uint32_t *)host(thr);
    if (o) *o = id;
    return 0;
}
static uint32_t wrap_mutex_init(uint32_t mu, uint32_t attr, uint32_t a, uint32_t b)
{
    (void)attr; (void)a; (void)b;
    pthread_mutex_t *m = calloc(1, sizeof(*m));
    pthread_mutex_init(m, NULL);
    uint32_t *o = (uint32_t *)host(mu);
    if (o) *o = tl_a32_intern_host(m);
    return 0;
}
static pthread_mutex_t *guest_mutex(uint32_t mu)
{
    uint32_t *o = (uint32_t *)host(mu);
    return o ? (pthread_mutex_t *)tl_a32_hostptr(*o) : NULL;
}
static uint32_t wrap_mutex_lock(uint32_t mu, uint32_t a, uint32_t b, uint32_t c)
{
    (void)a; (void)b; (void)c;
    pthread_mutex_t *m = guest_mutex(mu);
    return m ? (uint32_t)pthread_mutex_lock(m) : 0;
}
static uint32_t wrap_mutex_unlock(uint32_t mu, uint32_t a, uint32_t b, uint32_t c)
{
    (void)a; (void)b; (void)c;
    pthread_mutex_t *m = guest_mutex(mu);
    return m ? (uint32_t)pthread_mutex_unlock(m) : 0;
}
static uint32_t wrap_mutex_destroy(uint32_t mu, uint32_t a, uint32_t b, uint32_t c)
{ (void)mu; (void)a; (void)b; (void)c; return 0; }
static uint32_t wrap_cond_init(uint32_t cv, uint32_t attr, uint32_t a, uint32_t b)
{
    (void)attr; (void)a; (void)b;
    pthread_cond_t *c = calloc(1, sizeof(*c));
    pthread_cond_init(c, NULL);
    uint32_t *o = (uint32_t *)host(cv);
    if (o) *o = tl_a32_intern_host(c);
    return 0;
}
static pthread_cond_t *guest_cond(uint32_t cv)
{
    uint32_t *o = (uint32_t *)host(cv);
    return o ? (pthread_cond_t *)tl_a32_hostptr(*o) : NULL;
}
static uint32_t wrap_cond_signal(uint32_t cv, uint32_t a, uint32_t b, uint32_t c)
{
    (void)a; (void)b; (void)c;
    pthread_cond_t *x = guest_cond(cv);
    return x ? (uint32_t)pthread_cond_signal(x) : 0;
}
static uint32_t wrap_cond_broadcast(uint32_t cv, uint32_t a, uint32_t b, uint32_t c)
{
    (void)a; (void)b; (void)c;
    pthread_cond_t *x = guest_cond(cv);
    return x ? (uint32_t)pthread_cond_broadcast(x) : 0;
}
static uint32_t wrap_cond_wait(uint32_t cv, uint32_t mu, uint32_t a, uint32_t b)
{
    (void)a; (void)b;
    pthread_cond_t *x = guest_cond(cv);
    pthread_mutex_t *m = guest_mutex(mu);
    if (!x || !m) return 0;
    /* The interpreter's one CPU is held across guest code; Dynarmic holds no lock. */
    bool lk = !a32dyn_ready();
    int depth = Gdepth;
    if (lk) { Gdepth = 0; pthread_mutex_unlock(&Glk); }
    int r = pthread_cond_wait(x, m);
    if (lk) { pthread_mutex_lock(&Glk); Gdepth = depth; }
    return (uint32_t)r;
}
/* bionic's 32-bit pthread_attr_t is 24 bytes: flags, stack_base, stack_size, guard_size, sched_policy, sched_priority
 * (only LP64 adds 16 reserved bytes). This cleared 36, and a game's attr is a local: the 12 bytes past it are whatever
 * the compiler put above it, often the saved registers of the function or its stack canary. Score!'s
 * XGSThread_CreateThread came back with r4-r6 zeroed, so CXGSFile_AsyncQueue's constructor returned NULL and every
 * compressed asset (all its fonts) failed to stream; android_native_app_glue's ANativeActivity_onCreate hit
 * __stack_chk_fail (Football Heroes Online's start-up abort). The PC harness showed both. Fill it as bionic does. */
static uint32_t wrap_attr_init(uint32_t attr, uint32_t a, uint32_t b, uint32_t c)
{
    (void)a; (void)b; (void)c;
    uint32_t *o = (uint32_t *)host(attr);
    if (o) { memset(o, 0, 24); o[2] = 1u << 20; o[3] = 4096; }   /* stack_size as x_pthread_create gives, one guard page */
    return 0;
}
static uint32_t wrap_attr_set(uint32_t attr, uint32_t v, uint32_t a, uint32_t b) { (void)attr; (void)v; (void)a; (void)b; return 0; }
static uint32_t wrap_self(uint32_t a, uint32_t b, uint32_t c, uint32_t d)
{
    (void)a; (void)b; (void)c; (void)d;
    return tl_a32_intern_host((void *)pthread_self());
}
static uint32_t wrap_pthread_once(uint32_t once, uint32_t fn, uint32_t a, uint32_t b)
{
    (void)a; (void)b;
    uint32_t *o = (uint32_t *)host(once);
    if (!o || *o) return 0;
    *o = 1;
    if (fn) a32_call_inner(fn, 0, 0, 0, 0);
    return 0;
}

static uint32_t wrap_looper_prepare(uint32_t opts, uint32_t a, uint32_t b, uint32_t c)
{
    (void)a; (void)b; (void)c;
    void *(*prep)(int) = tl_bionic_find("ALooper_prepare");
    void *l = prep ? prep((int)opts) : NULL;
    return tl_a32_intern_host(l);
}
static uint32_t wrap_looper_addfd(uint32_t lo, uint32_t fd, uint32_t ident, uint32_t events)
{
    int (*add)(void *, int, int, int, void *, void *) = tl_bionic_find("ALooper_addFd");
    void *l = tl_a32_hostptr(lo);
    /* glue passes callback = NULL and a guest source pointer as data; pollAll returns the ident */
    uint32_t data = load32(CPU.r[R_SP] + 4);
    return add && l ? (uint32_t)add(l, (int)fd, (int)ident, (int)events, NULL, (void *)(uintptr_t)data) : -1u;
}
static uint32_t wrap_looper_poll(uint32_t timeout, uint32_t out_fd, uint32_t out_ev, uint32_t out_data)
{
    int (*poll)(int, int *, int *, void **) = tl_bionic_find("ALooper_pollAll");
    int fd = 0, ev = 0; void *data = NULL;
    int r = poll ? poll((int)timeout, &fd, &ev, &data) : -1;
    uint32_t *a = (uint32_t *)host(out_fd); if (a) *a = (uint32_t)fd;
    uint32_t *b = (uint32_t *)host(out_ev); if (b) *b = (uint32_t)ev;
    uint32_t *c = (uint32_t *)host(out_data); if (c) *c = (uint32_t)(uintptr_t)data;
    return (uint32_t)r;
}
static uint32_t wrap_asset_open(uint32_t am, uint32_t name, uint32_t mode, uint32_t a)
{
    (void)a;
    void *(*open)(void *, const char *, int) = tl_bionic_find("AAssetManager_open");
    const char *n = (const char *)host(name);
    void *mgr = tl_a32_hostptr(am);
    if (!mgr) mgr = tl_bionic_find("AAssetManager_fromJava") ? ((void *(*)(void *, void *))tl_bionic_find("AAssetManager_fromJava"))(tl_jni_env(), NULL) : NULL;
    if (!open || !n) return 0;
    /* names as games pass them: "/data/x" and "./data/x" mean "data/x"; and a name whose case differs from the
       APK's (Score!'s "Data/FE/UI/..." against assets/data/fe/ui/...) is tried again in lower case */
    while (n[0] == '/' || (n[0] == '.' && n[1] == '/')) n += n[0] == '/' ? 1 : 2;
    void *asset = open(mgr, n, (int)mode);
    if (!asset) {
        char low[512]; size_t i = 0;
        for (; n[i] && i < sizeof(low) - 1; i++) low[i] = (char)((n[i] >= 'A' && n[i] <= 'Z') ? n[i] + 32 : n[i]);
        low[i] = 0;
        if (strcmp(low, n)) asset = open(mgr, low, (int)mode);
    }
    /* Texture lookups probe one extension after another (Score! tries .pvrx .pvr .png .bmp .jpg .tga), so their misses are
     * normal and get a cap of their own; other misses, and every font or data file, are always worth a line. */
    static _Atomic int found, missed, missed_img, other;
    const char *dot = strrchr(n, '.');
    char ext[8] = { 0 };
    for (int i = 0; dot && i < 7 && dot[i + 1]; i++) ext[i] = (char)((dot[i + 1] >= 'A' && dot[i + 1] <= 'Z') ? dot[i + 1] + 32 : dot[i + 1]);
    bool img = !strcmp(ext, "pvrx") || !strcmp(ext, "pvr") || !strcmp(ext, "png") || !strcmp(ext, "bmp") || !strcmp(ext, "jpg") || !strcmp(ext, "tga");
    bool note = !strcmp(ext, "fnt") || strstr(n, "font") || strstr(n, "Font");
    if (asset) {
        if (note) { if (atomic_fetch_add(&other, 1) < 200) tl_log_line("a32: asset %s opened (%lld bytes)", n,
                        tl_bionic_find("AAsset_getLength") ? (long long)((off_t (*)(void *))tl_bionic_find("AAsset_getLength"))(asset) : -1LL); }
        else if (atomic_fetch_add(&found, 1) < 3) tl_log_line("a32: asset %s opened", n);
    }
    else if (img ? atomic_fetch_add(&missed_img, 1) < 40 : atomic_fetch_add(&missed, 1) < 200) tl_log_line("a32: asset %s not in the APK", n);
    return tl_a32_intern_host(asset);
}
/* AAssetManager_fromJava(env, obj): Husk has one asset manager; the guest gets a handle to it (it was stubbed to 0) */
static uint32_t wrap_asset_mgr(uint32_t env, uint32_t obj, uint32_t a, uint32_t b)
{
    (void)env; (void)obj; (void)a; (void)b;
    void *(*fj)(void *, void *) = tl_bionic_find("AAssetManager_fromJava");
    return tl_a32_intern_host(fj ? fj(tl_jni_env(), NULL) : NULL);
}
static uint32_t wrap_asset_read(uint32_t ast, uint32_t buf, uint32_t n, uint32_t a)
{
    (void)a;
    int (*rd)(void *, void *, size_t) = tl_bionic_find("AAsset_read");
    uint8_t *p = host(buf);
    void *h = tl_a32_hostptr(ast);
    return rd && h && p ? (uint32_t)rd(h, p, n) : 0;
}
static uint32_t wrap_asset_close(uint32_t ast, uint32_t a, uint32_t b, uint32_t c)
{
    (void)a; (void)b; (void)c;
    void (*cl)(void *) = tl_bionic_find("AAsset_close");
    void *h = tl_a32_hostptr(ast);
    if (cl && h) cl(h);
    if (h) tl_a32_forget_host(ast);
    return 0;
}
static uint32_t wrap_asset_len(uint32_t ast, uint32_t a, uint32_t b, uint32_t c)
{
    (void)a; (void)b; (void)c;
    off_t (*ln)(void *) = tl_bionic_find("AAsset_getLength");
    void *h = tl_a32_hostptr(ast);
    return ln && h ? (uint32_t)ln(h) : 0;
}
/* EGL for 32-bit code: displays, configs, surfaces and contexts are host pointers, so the guest holds them as
 * handles (tl_a32_intern_host gives the same handle for the same pointer, so eglGetCurrent* round-trips). Every
 * call a NativeActivity game makes is translated; one not listed here gets its handle arguments passed through
 * as 0 rather than as garbage. */
#define EH(v) tl_a32_hostptr(v)
static void *resolve_imp(const char *name);
static uint32_t egl_guest_string(const char *s)
{
    static struct { const char *h; uint32_t g; } cache[16];
    static pthread_mutex_t lk = PTHREAD_MUTEX_INITIALIZER;
    if (!s) return 0;
    uint32_t g = 0;
    pthread_mutex_lock(&lk);
    for (int i = 0; i < 16; i++) if (cache[i].h == s) { g = cache[i].g; break; }
    if (!g) {
        size_t n = strlen(s) + 1;
        g = tl_a32_alloc((uint32_t)n);
        if (g) {
            memcpy(host(g), s, n);
            for (int i = 0; i < 16; i++) if (!cache[i].h) { cache[i].h = s; cache[i].g = g; break; }
        }
    }
    pthread_mutex_unlock(&lk);
    return g;
}
static uint32_t egl_configs_out(void **cfg, int n, uint32_t out, int size)
{
    uint32_t *o = (uint32_t *)host(out);
    if (!o) return (uint32_t)n;
    int k = n < size ? n : size;
    for (int i = 0; i < k; i++) o[i] = tl_a32_intern_host(cfg[i]);
    return (uint32_t)k;
}
/* The game's own eglSwapBuffers calls: a NativeActivity game draws on its own thread, and Husk's compositor keeps counting
 * frames (views over it) even when that thread is stuck, so the stall watcher looks at these once there are any. */
static _Atomic unsigned long Gguest_swaps;
static uint32_t wrap_egl(const char *name, uint32_t r0, uint32_t r1, uint32_t r2, uint32_t r3)
{
    void *fn = tl_egl_resolve(name);
    if (!fn) fn = tl_bionic_find(name);
    if (!fn) { tl_log_line("a32: egl %s missing", name); return 0; }
    uint32_t s0 = load32(CPU.r[R_SP]);   /* a fifth argument */
    if (!strcmp(name, "eglGetDisplay"))
        return tl_a32_intern_host(((void *(*)(void *))fn)((void *)(uintptr_t)r0));
    if (!strcmp(name, "eglInitialize"))
        return (uint32_t)((int (*)(void *, int32_t *, int32_t *))fn)(EH(r0), (int32_t *)host(r1), (int32_t *)host(r2));
    if (!strcmp(name, "eglTerminate"))
        return (uint32_t)((int (*)(void *))fn)(EH(r0));
    if (!strcmp(name, "eglSwapInterval"))
        return (uint32_t)((int (*)(void *, int))fn)(EH(r0), (int)r1);
    if (!strcmp(name, "eglQueryString"))
        return egl_guest_string(((const char *(*)(void *, int))fn)(EH(r0), (int)r1));
    if (!strcmp(name, "eglChooseConfig") || !strcmp(name, "eglGetConfigs")) {
        bool choose = name[3] == 'C';
        int size = (int)(choose ? r3 : r2);
        uint32_t out = choose ? r2 : r1, numva = choose ? s0 : r3;
        void *cfg[64];
        int n = 0, ok;
        if (choose) ok = ((int (*)(void *, const int *, void **, int, int *))fn)(EH(r0), (const int *)host(r1), cfg, 64, &n);
        else ok = ((int (*)(void *, void **, int, int *))fn)(EH(r0), cfg, 64, &n);
        if (n > 64) n = 64;
        uint32_t k = out ? egl_configs_out(cfg, n, out, size) : (uint32_t)n;
        int32_t *num = (int32_t *)host(numva); if (num) *num = (int32_t)k;
        return (uint32_t)ok;
    }
    if (!strcmp(name, "eglGetConfigAttrib"))
        return (uint32_t)((int (*)(void *, void *, int, int32_t *))fn)(EH(r0), EH(r1), (int)r2, (int32_t *)host(r3));
    if (!strcmp(name, "eglQuerySurface") || !strcmp(name, "eglQueryContext"))
        return (uint32_t)((int (*)(void *, void *, int, int32_t *))fn)(EH(r0), EH(r1), (int)r2, (int32_t *)host(r3));
    if (!strcmp(name, "eglSurfaceAttrib"))
        return (uint32_t)((int (*)(void *, void *, int, int))fn)(EH(r0), EH(r1), (int)r2, (int)r3);
    if (!strcmp(name, "eglCreateWindowSurface") || !strcmp(name, "eglCreateContext"))
        return tl_a32_intern_host(((void *(*)(void *, void *, void *, const int *))fn)(EH(r0), EH(r1), EH(r2), (const int *)host(r3)));
    if (!strcmp(name, "eglCreatePbufferSurface"))
        return tl_a32_intern_host(((void *(*)(void *, void *, const int *))fn)(EH(r0), EH(r1), (const int *)host(r2)));
    if (!strcmp(name, "eglMakeCurrent"))
        return (uint32_t)((int (*)(void *, void *, void *, void *))fn)(EH(r0), EH(r1), EH(r2), EH(r3));   /* four arguments: the context is r3 */
    if (name[3] == 'S' && !strcmp(name, "eglSwapBuffers")) atomic_fetch_add(&Gguest_swaps, 1);
    if (!strcmp(name, "eglSwapBuffers") || !strcmp(name, "eglDestroySurface") || !strcmp(name, "eglDestroyContext"))
        return (uint32_t)((int (*)(void *, void *))fn)(EH(r0), EH(r1));
    if (!strcmp(name, "eglGetCurrentContext") || !strcmp(name, "eglGetCurrentDisplay"))
        return tl_a32_intern_host(((void *(*)(void))fn)());
    if (!strcmp(name, "eglGetCurrentSurface"))
        return tl_a32_intern_host(((void *(*)(int))fn)((int)r0));
    if (!strcmp(name, "eglGetError") || !strcmp(name, "eglWaitGL") || !strcmp(name, "eglReleaseThread") || !strcmp(name, "eglQueryAPI"))
        return (uint32_t)((int (*)(void))fn)();
    if (!strcmp(name, "eglBindAPI") || !strcmp(name, "eglWaitNative"))
        return (uint32_t)((int (*)(int))fn)((int)r0);
    if (!strcmp(name, "eglGetProcAddress")) {
        /* a guest-callable import slot for the name (the GL bridge's), not a host pointer the guest can't run */
        const char *n = (const char *)host(r0);
        void *xd = NULL;
        if (!n || (!a32x_find(n, &xd) && strncmp(n, "egl", 3))) {
            static atomic_int missed;
            if (n && atomic_fetch_add(&missed, 1) < 24) tl_log_line("a32: eglGetProcAddress(\"%.60s\"): not in the 32-bit GL table; the game gets NULL", n);
            return 0;
        }
        return (uint32_t)(uintptr_t)resolve_imp(n);
    }
    static int said;
    if (said++ < 20) tl_log_line("a32: %s is not translated for 32-bit code; returning 0", name);
    return 0;
}
#undef EH

static void seed_imports(void)
{
    intern_imp("memcpy", (void *)(uintptr_t)wrap_memcpy, 0);
    intern_imp("memmove", (void *)(uintptr_t)wrap_memmove, 0);
    intern_imp("memset", (void *)(uintptr_t)wrap_memset, 0);
    intern_imp("memcmp", (void *)(uintptr_t)wrap_memcmp, 0);
    intern_imp("strlen", (void *)(uintptr_t)wrap_strlen, 0);
    intern_imp("strcmp", (void *)(uintptr_t)wrap_strcmp, 0);
    intern_imp("strcpy", (void *)(uintptr_t)wrap_strcpy, 0);
    intern_imp("strncpy", (void *)(uintptr_t)wrap_strncpy, 0);
    intern_imp("strncmp", (void *)(uintptr_t)wrap_strncmp, 0);
    intern_imp("malloc", (void *)(uintptr_t)wrap_malloc, 0);
    intern_imp("free", (void *)(uintptr_t)wrap_free, 0);
    intern_imp("calloc", (void *)(uintptr_t)wrap_calloc, 0);
    intern_imp("realloc", (void *)(uintptr_t)wrap_realloc, 0);
    intern_imp("abort", (void *)(uintptr_t)wrap_abort, 0);
    intern_imp("__stack_chk_fail", (void *)(uintptr_t)wrap_abort, 0);
    intern_imp("__android_log_print", (void *)(uintptr_t)wrap_log, 0);
    intern_imp("__android_log_write", (void *)(uintptr_t)wrap_log, 0);
    intern_imp("__aeabi_atexit", (void *)(uintptr_t)wrap_aeabi_atexit, 0);
    intern_imp("__cxa_atexit", (void *)(uintptr_t)wrap_aeabi_atexit, 0);
    intern_imp("__cxa_finalize", (void *)(uintptr_t)wrap_ok, 0);
    intern_imp("pipe", (void *)(uintptr_t)wrap_pipe, 0);
    intern_imp("close", (void *)(uintptr_t)wrap_close, 0);
    intern_imp("read", (void *)(uintptr_t)wrap_read, 0);
    intern_imp("write", (void *)(uintptr_t)wrap_write, 0);
    intern_imp("fcntl", (void *)(uintptr_t)wrap_fcntl, 0);
    intern_imp("pthread_create", (void *)(uintptr_t)wrap_pthread_create, 0);
    intern_imp("pthread_mutex_init", (void *)(uintptr_t)wrap_mutex_init, 0);
    intern_imp("pthread_mutex_lock", (void *)(uintptr_t)wrap_mutex_lock, 0);
    intern_imp("pthread_mutex_unlock", (void *)(uintptr_t)wrap_mutex_unlock, 0);
    intern_imp("pthread_mutex_destroy", (void *)(uintptr_t)wrap_mutex_destroy, 0);
    intern_imp("pthread_cond_init", (void *)(uintptr_t)wrap_cond_init, 0);
    intern_imp("pthread_cond_wait", (void *)(uintptr_t)wrap_cond_wait, 0);
    intern_imp("pthread_cond_signal", (void *)(uintptr_t)wrap_cond_signal, 0);
    intern_imp("pthread_cond_broadcast", (void *)(uintptr_t)wrap_cond_broadcast, 0);
    intern_imp("pthread_cond_destroy", (void *)(uintptr_t)wrap_ok, 0);
    intern_imp("pthread_mutexattr_init", (void *)(uintptr_t)wrap_ok, 0);
    intern_imp("pthread_mutexattr_settype", (void *)(uintptr_t)wrap_ok, 0);
    intern_imp("pthread_mutexattr_destroy", (void *)(uintptr_t)wrap_ok, 0);
    intern_imp("pthread_attr_init", (void *)(uintptr_t)wrap_attr_init, 0);
    intern_imp("pthread_attr_setdetachstate", (void *)(uintptr_t)wrap_attr_set, 0);
    intern_imp("pthread_attr_setstacksize", (void *)(uintptr_t)wrap_attr_set, 0);
    intern_imp("pthread_attr_setschedparam", (void *)(uintptr_t)wrap_attr_set, 0);
    intern_imp("pthread_attr_destroy", (void *)(uintptr_t)wrap_ok, 0);
    intern_imp("pthread_attr_getdetachstate", (void *)(uintptr_t)wrap_ok, 0);
    intern_imp("pthread_self", (void *)(uintptr_t)wrap_self, 0);
    intern_imp("pthread_detach", (void *)(uintptr_t)wrap_ok, 0);
    intern_imp("pthread_join", (void *)(uintptr_t)wrap_ok, 0);
    intern_imp("pthread_once", (void *)(uintptr_t)wrap_pthread_once, 0);
    intern_imp("ALooper_prepare", (void *)(uintptr_t)wrap_looper_prepare, 0);
    intern_imp("ALooper_pollAll", (void *)(uintptr_t)wrap_looper_poll, 0);
    intern_imp("ALooper_addFd", (void *)(uintptr_t)wrap_looper_addfd, 0);
    intern_imp("AAssetManager_open", (void *)(uintptr_t)wrap_asset_open, 0);
    intern_imp("AAssetManager_fromJava", (void *)(uintptr_t)wrap_asset_mgr, 0);
    intern_imp("AAsset_read", (void *)(uintptr_t)wrap_asset_read, 0);
    intern_imp("AAsset_close", (void *)(uintptr_t)wrap_asset_close, 0);
    intern_imp("AAsset_getLength", (void *)(uintptr_t)wrap_asset_len, 0);
    intern_imp("AAsset_getLength64", (void *)(uintptr_t)wrap_asset_len, 0);
    intern_imp("__aeabi_uidiv", (void *)(uintptr_t)wrap_uidiv, 0);
    intern_imp("__aeabi_uidivmod", (void *)(uintptr_t)wrap_uidivmod, 0);
    intern_imp("__aeabi_idiv", (void *)(uintptr_t)wrap_idiv, 0);
    intern_imp("__aeabi_idivmod", (void *)(uintptr_t)wrap_idivmod, 0);
    intern_imp("__aeabi_uldivmod", (void *)(uintptr_t)wrap_uldivmod, 0);
    intern_imp("__aeabi_memcpy", (void *)(uintptr_t)wrap_memcpy, 0);
    intern_imp("__aeabi_memcpy4", (void *)(uintptr_t)wrap_memcpy, 0);
    intern_imp("__aeabi_memcpy8", (void *)(uintptr_t)wrap_memcpy, 0);
    intern_imp("__aeabi_memmove", (void *)(uintptr_t)wrap_memmove, 0);
    intern_imp("__aeabi_memmove4", (void *)(uintptr_t)wrap_memmove, 0);
    intern_imp("__aeabi_memmove8", (void *)(uintptr_t)wrap_memmove, 0);
    intern_imp("__aeabi_memset", (void *)(uintptr_t)wrap_aeabi_memset, 0);
    intern_imp("__aeabi_memset4", (void *)(uintptr_t)wrap_aeabi_memset, 0);
    intern_imp("__aeabi_memset8", (void *)(uintptr_t)wrap_aeabi_memset, 0);
    intern_imp("__aeabi_memclr", (void *)(uintptr_t)wrap_memclr, 0);
    intern_imp("__aeabi_memclr4", (void *)(uintptr_t)wrap_memclr, 0);
    intern_imp("__aeabi_memclr8", (void *)(uintptr_t)wrap_memclr, 0);
}

static void *resolve_imp(const char *name)
{
    /* data the guest reads in place (__sF, ctype tables, the stack guard): guest memory, not a slot */
    uint32_t dva = a32x_data(name);
    if (dva) return (void *)(uintptr_t)dva;
    /* husk-tl-arm32-libc.c's version, ahead of the few seeded here */
    void *xd = NULL;
    a32x_fn xf = a32x_find(name, &xd);
    if (xf) {
        int i = intern_imp(name, (void *)(uintptr_t)xf, 1);
        if (i < 0) return NULL;
        Gimp_fn[i] = (void *)(uintptr_t)xf;
        Gimp_kind[i] = 1;
        Gimp_data[i] = xd;
        return (void *)(uintptr_t)imp_va(i);
    }
    for (int i = 0; i < Gnimp; i++) if (!strcmp(Gimp_name[i], name)) return (void *)(uintptr_t)imp_va(i);
    void *fn = (void *)(uintptr_t)wrap_ok;
    if (!strncmp(name, "AAsset", 6) && strstr(name, "open")) fn = (void *)(uintptr_t)wrap_asset_open;
    else if (!strcmp(name, "ALooper_pollOnce")) fn = (void *)(uintptr_t)wrap_looper_poll;
    int i = intern_imp(name, fn, 0);
    /* pthread_* and the NDK's A* names are logged too: AAssetManager_fromJava and pthread_exit hid here as silent stubs */
    if (i >= 0 && strncmp(name, "egl", 3) && strncmp(name, "__aeabi_", 8)
        && strncmp(name, "__cxa_", 6) && strncmp(name, "__gnu_", 6)
        && strncmp(name, "_Unwind", 7))
        tl_log_line("a32: import %s stubbed", name);
    return i >= 0 ? (void *)(uintptr_t)imp_va(i) : NULL;
}

/* dlsym(handle, name) for a name no loaded guest library exports: a guest-callable slot when Husk implements it (the GL
 * bridge's functions, libc, the NDK), 0 otherwise -- never a stub, since a game decides from NULL whether a feature is
 * there (Score! looks up glMapBufferOES by name). */
uint32_t tl_a32_known_import(const char *name);
uint32_t tl_a32_known_import(const char *name)
{
    if (!name || !*name) return 0;
    uint32_t dva = a32x_data(name);
    if (dva) return dva;
    void *xd = NULL;
    bool known = a32x_find(name, &xd) != NULL;
    for (int i = 0; !known && i < Gnimp; i++) if (!strcmp(Gimp_name[i], name) && Gimp_fn[i] != (void *)(uintptr_t)wrap_ok) known = true;
    return known ? (uint32_t)(uintptr_t)resolve_imp(name) : 0;
}

/* ------------------------------------------------------------------ JNI 32-bit */

enum {
    J_GetVersion = 4, J_FindClass = 6, J_ThrowNew = 14, J_ExceptionOccurred = 15,
    J_ExceptionDescribe = 16, J_ExceptionClear = 17, J_ExceptionCheck = 228,
    J_NewGlobalRef = 21, J_DeleteLocalRef = 23, J_IsSameObject = 24,
    J_NewObject = 28, J_GetObjectClass = 31, J_GetMethodID = 33,
    J_CallObjectMethod = 34, J_CallBooleanMethod = 37, J_CallIntMethod = 49, J_CallVoidMethod = 61,
    J_GetFieldID = 94, J_GetObjectField = 95, J_GetIntField = 100, J_SetObjectField = 104,
    J_GetStaticMethodID = 113, J_CallStaticObjectMethod = 114, J_CallStaticIntMethod = 129,
    J_CallStaticVoidMethod = 141, J_GetStaticFieldID = 144, J_GetStaticObjectField = 145,
    J_SetStaticObjectField = 154, J_GetStringUTFChars = 169,
    J_ReleaseStringUTFChars = 170, J_GetArrayLength = 171, J_RegisterNatives = 215,
    J_GetJavaVM = 219, J_NewStringUTF = 167
};

static tl_jmeth *Gmids[1024];
static tl_jfield *Gfids[1024];
static int nGmids = 1, nGfids = 1;
static uint32_t to_mid(tl_jmeth *m)
{
    if (!m) return 0;
    for (int i = 1; i < nGmids; i++) if (Gmids[i] == m) return (uint32_t)i;
    if (nGmids >= 1024) return 0;
    int i = nGmids++; Gmids[i] = m; return (uint32_t)i;
}
static tl_jmeth *from_mid(uint32_t h) { return h && h < 1024 ? Gmids[h] : NULL; }
static uint32_t to_fid(tl_jfield *f)
{
    if (!f) return 0;
    for (int i = 1; i < nGfids; i++) if (Gfids[i] == f) return (uint32_t)i;
    if (nGfids >= 1024) return 0;
    int i = nGfids++; Gfids[i] = f; return (uint32_t)i;
}
static tl_jfield *from_fid(uint32_t h) { return h && h < 1024 ? Gfids[h] : NULL; }

static uint32_t pack_ret(tl_jmeth *m, jvalue r)
{
    if (!m) return 0;
    switch (m->retk) {
    case 'L': case '[': return to_h(r.l);
    case 'J': case 'D': CPU.r[1] = (uint32_t)((uint64_t)r.j >> 32); return (uint32_t)r.j;
    case 'Z': return r.z;
    case 'B': return (uint32_t)(int32_t)r.b;
    case 'C': return r.c;
    case 'S': return (uint32_t)(int32_t)r.s;
    case 'V': return 0;
    default: return (uint32_t)r.i;   /* I, and F as its bits */
    }
}

/* The arguments of a Call*Method: form 0 the variadic ones (from first_reg on, then the stack), form 1 a va_list
 * at list, form 2 a jvalue array at list. In the first two a float arrives promoted to a double. */
static void jni_args(tl_jmeth *m, int form, int first_reg, uint32_t list, jvalue *args)
{
    a32x_args ar;
    if (form == 0) a32x_args_regs(&ar, &CPU, first_reg);
    else a32x_args_va(&ar, list);
    for (int i = 0; i < m->nargs && i < 40; i++) {
        char k = m->argk[i];
        if (form == 2) {
            uint32_t lo = load32(list + 8u * (uint32_t)i), hi = load32(list + 8u * (uint32_t)i + 4);
            switch (k) {
            case 'L': case '[': args[i].l = from_h(lo); break;
            case 'J': case 'D': args[i].j = (int64_t)(((uint64_t)hi << 32) | lo); break;
            case 'Z': args[i].z = (uint8_t)lo; break;
            case 'B': args[i].b = (int8_t)lo; break;
            case 'C': args[i].c = (uint16_t)lo; break;
            case 'S': args[i].s = (int16_t)lo; break;
            default: args[i].i = (int32_t)lo; break;
            }
            continue;
        }
        switch (k) {
        case 'J': args[i].j = (int64_t)a32x_arg64(&ar); break;
        case 'D': { uint64_t b = a32x_arg64(&ar); memcpy(&args[i].d, &b, 8); break; }
        case 'F': { uint64_t b = a32x_arg64(&ar); double dv; memcpy(&dv, &b, 8); args[i].f = (float)dv; break; }
        case 'L': case '[': args[i].l = from_h(a32x_arg32(&ar)); break;
        case 'Z': args[i].z = (uint8_t)a32x_arg32(&ar); break;
        case 'B': args[i].b = (int8_t)a32x_arg32(&ar); break;
        case 'C': args[i].c = (uint16_t)a32x_arg32(&ar); break;
        case 'S': args[i].s = (int16_t)a32x_arg32(&ar); break;
        default: args[i].i = (int32_t)a32x_arg32(&ar); break;
        }
    }
}

/* A Java method the game called threw: what and where, for the first few (the game usually clears it and carries on
 * with an empty result, which shows up as something missing, not as an error). The exception stays pending. */
static void log_java_throw(tl_jmeth *m)
{
    static _Atomic int shown;
    jobj *e = tl_jni_pending_object();
    if (!e || atomic_fetch_add(&shown, 1) >= 25) return;
    char buf[400];
    tl_log_line("a32: %s.%s%s threw %s", m && m->cls && m->cls->name ? m->cls->name : "?", m && m->name ? m->name : "?",
                m && m->sig ? m->sig : "", tl_dvm_describe_pending(buf, sizeof(buf)) ? buf : "?");
    tl_jni_clear();
    jvalue a[1], st; a[0].j = 0; a[0].l = e;
    if (tl_dvm_call_static("android/util/Log", "getStackTraceString", "(Ljava/lang/Throwable;)Ljava/lang/String;", a, &st)) {
        const char *tx = tl_jni_string(st.l);
        for (int ln = 0; tx && *tx && ln < 12; ln++) {
            const char *nl = strchr(tx, '\n');
            if (ln) tl_log_line("a32:   %.*s", nl ? (int)(nl - tx) : (int)strlen(tx), tx);
            if (!nl) break;
            tx = nl + 1;
        }
    }
    tl_jni_clear();
    tl_jni_set_pending(e);
}

/* Gamevil's font helper (com.gamevil.nexus2.NexusFont) makes the game's text into a Java string with
 * new String(bytes, "KSC5601") or "UTF-16LE", and quietly leaves the string empty when the runtime has no such charset.
 * Husk's has no KSC5601 (Korean EUC-KR / CP949), so every word-wrapped box (dialogue, descriptions) came out blank while
 * single-line labels drew. Its byte-array setters are done here instead, with iOS's own decoders, into the field they set. */
/* Call<Type>Method{,V,A}: kind 0 virtual (obj, mid, ...), 1 nonvirtual (obj, clazz, mid, ...), 2 static (clazz, mid, ...) */
static uint32_t jni_call_method(int kind, int form)
{
    uint32_t mid = kind == 1 ? CPU.r[3] : CPU.r[2];
    tl_jmeth *m = from_mid(mid);
    if (!m) return 0;
    jobj *self = kind == 2 ? NULL : from_h(CPU.r[1]);
    jvalue args[40];
    memset(args, 0, sizeof(args));
    uint32_t list = kind == 1 ? load32(CPU.r[R_SP]) : CPU.r[3];
    jni_args(m, form, kind == 1 ? 4 : 3, list, args);
    jvalue r = tl_jni_invoke(self, m, kind == 1, args);
    if (tl_jni_pending()) log_java_throw(m);
    return pack_ret(m, r);
}

static uint32_t jni_new_object(int form)
{
    jobj *c = from_h(CPU.r[1]);
    tl_jmeth *m = from_mid(CPU.r[2]);
    if (!c || c->kind != TL_K_CLASS) return 0;
    jobj *o = tl_jni_new_object(c->klass.jc);
    if (o && m) {
        jvalue args[40];
        memset(args, 0, sizeof(args));
        jni_args(m, form, 3, CPU.r[3], args);
        tl_jni_invoke(o, m, true, args);
        if (tl_jni_pending()) log_java_throw(m);
    }
    return to_h(o);
}

static uint32_t jni_get_field(bool is_static)
{
    tl_jfield *f = from_fid(CPU.r[2]);
    jobj *o = from_h(CPU.r[1]);
    jvalue *s = o && f ? tl_jni_field_slot(o, f) : NULL;
    if (!s) return 0;
    (void)is_static;
    switch (f->sig ? f->sig[0] : 'I') {
    case 'L': case '[': return to_h(s->l);
    case 'Z': return s->z;
    case 'B': return (uint32_t)(int32_t)s->b;
    case 'C': return s->c;
    case 'S': return (uint32_t)(int32_t)s->s;
    case 'J': case 'D': CPU.r[1] = (uint32_t)((uint64_t)s->j >> 32); return (uint32_t)s->j;
    default: return (uint32_t)s->i;
    }
}

static uint32_t jni_set_field(bool is_static)
{
    tl_jfield *f = from_fid(CPU.r[2]);
    jobj *o = from_h(CPU.r[1]);
    jvalue *s = o && f ? tl_jni_field_slot(o, f) : NULL;
    if (!s) return 0;
    (void)is_static;
    a32x_args ar;
    a32x_args_regs(&ar, &CPU, 3);
    switch (f->sig ? f->sig[0] : 'I') {
    case 'L': case '[': s->l = from_h(a32x_arg32(&ar)); break;
    case 'J': s->j = (int64_t)a32x_arg64(&ar); break;
    case 'D': { uint64_t b = a32x_arg64(&ar); memcpy(&s->d, &b, 8); break; }
    case 'Z': s->j = 0; s->z = (uint8_t)a32x_arg32(&ar); break;
    case 'B': s->j = 0; s->b = (int8_t)a32x_arg32(&ar); break;
    case 'C': s->j = 0; s->c = (uint16_t)a32x_arg32(&ar); break;
    case 'S': s->j = 0; s->s = (int16_t)a32x_arg32(&ar); break;
    default: s->j = 0; s->i = (int32_t)a32x_arg32(&ar); break;   /* I, and F as its bits */
    }
    return 0;
}

static jobj *prim_array(uint32_t h)
{
    jobj *o = from_h(h);
    return o && o->kind == TL_K_PRIM_ARRAY ? o : NULL;
}

/* Get<Type>ArrayElements / GetPrimitiveArrayCritical: a copy in guest memory, written back on release */
static uint32_t jni_get_elements(uint32_t arr, uint32_t is_copy)
{
    jobj *o = prim_array(arr);
    if (!o) return 0;
    uint32_t n = o->arr.len * o->arr.esz;
    uint32_t p = a32x_malloc(n ? n : 1);
    if (!p) return 0;
    if (n && o->arr.data) memcpy(host(p), o->arr.data, n);
    if (is_copy) store8(is_copy, 1);
    return p;
}
static uint32_t jni_release_elements(uint32_t arr, uint32_t p, uint32_t mode)
{
    jobj *o = prim_array(arr);
    if (o && p && mode != 2 && o->arr.data) memcpy(o->arr.data, host(p), (size_t)o->arr.len * o->arr.esz);
    if (mode != 1) a32x_free(p);
    return 0;
}
/* Get/Set<Type>ArrayRegion(env, array, start, len, buf) */
static uint32_t jni_array_region(bool set)
{
    jobj *o = prim_array(CPU.r[1]);
    uint32_t start = CPU.r[2], len = CPU.r[3], buf = load32(CPU.r[R_SP]);
    uint8_t *b = host(buf);
    if (!o || !b || (uint64_t)start + len > o->arr.len) {
        tl_jni_throw("java/lang/ArrayIndexOutOfBoundsException", "");
        return 0;
    }
    uint8_t *a = (uint8_t *)o->arr.data + (size_t)start * o->arr.esz;
    if (set) memcpy(a, b, (size_t)len * o->arr.esz);
    else memcpy(b, a, (size_t)len * o->arr.esz);
    return 0;
}

/* A Java string as UTF-16 */
static uint32_t utf16_of(const char *s, uint16_t *out, uint32_t max)
{
    uint32_t n = 0;
    const uint8_t *p = (const uint8_t *)(s ? s : "");
    while (*p) {
        uint32_t cp;
        if (*p < 0x80) cp = *p++;
        else if ((*p & 0xE0) == 0xC0 && p[1]) { cp = ((p[0] & 0x1Fu) << 6) | (p[1] & 0x3Fu); p += 2; }
        else if ((*p & 0xF0) == 0xE0 && p[1] && p[2]) { cp = ((p[0] & 0x0Fu) << 12) | ((p[1] & 0x3Fu) << 6) | (p[2] & 0x3Fu); p += 3; }
        else if ((*p & 0xF8) == 0xF0 && p[1] && p[2] && p[3]) {
            cp = ((p[0] & 0x07u) << 18) | ((p[1] & 0x3Fu) << 12) | ((p[2] & 0x3Fu) << 6) | (p[3] & 0x3Fu); p += 4;
        } else { cp = 0xFFFD; p++; }
        if (cp >= 0x10000) {
            cp -= 0x10000;
            if (out && n < max) out[n] = (uint16_t)(0xD800 + (cp >> 10));
            n++;
            if (out && n < max) out[n] = (uint16_t)(0xDC00 + (cp & 0x3FF));
            n++;
        } else { if (out && n < max) out[n] = (uint16_t)cp; n++; }
    }
    return n;
}
static uint32_t jni_string_chars(uint32_t str, uint32_t is_copy)
{
    const char *u = tl_jni_string(from_h(str));
    uint32_t n = utf16_of(u, NULL, 0);
    uint32_t p = a32x_malloc((n + 1) * 2);
    if (!p) return 0;
    utf16_of(u, (uint16_t *)(void *)host(p), n);
    store16(p + n * 2, 0);
    if (is_copy) store8(is_copy, 1);
    return p;
}
static uint32_t jni_new_string(uint32_t chars, uint32_t len)
{
    const uint8_t *b = host(chars);
    char *u = malloc((size_t)len * 3 + 1);
    if (!u) return 0;
    size_t k = 0;
    for (uint32_t i = 0; b && i < len; i++) {
        uint32_t cp = (uint32_t)b[2 * i] | ((uint32_t)b[2 * i + 1] << 8);
        if (cp < 0x80) u[k++] = (char)cp;
        else if (cp < 0x800) { u[k++] = (char)(0xC0 | (cp >> 6)); u[k++] = (char)(0x80 | (cp & 0x3F)); }
        else { u[k++] = (char)(0xE0 | (cp >> 12)); u[k++] = (char)(0x80 | ((cp >> 6) & 0x3F)); u[k++] = (char)(0x80 | (cp & 0x3F)); }
    }
    u[k] = 0;
    uint32_t h = to_h(tl_jni_new_string(u));
    free(u);
    return h;
}

static bool class_is(const tl_jclass *k, const tl_jclass *want)
{
    for (int n = 0; k && n < 64; k = k->super, n++)
        if (k == want || (k->name && want->name && !strcmp(k->name, want->name))) return true;
    return false;
}

static uint32_t jcall(int id, uint32_t *a)
{
    (void)tl_jni_env();
    if (id >= 34 && id <= 63) return jni_call_method(0, (id - 34) % 3);
    if (id >= 64 && id <= 93) return jni_call_method(1, (id - 64) % 3);
    if (id >= 114 && id <= 143) return jni_call_method(2, (id - 114) % 3);
    if (id >= 95 && id <= 103) return jni_get_field(false);
    if (id >= 104 && id <= 112) return jni_set_field(false);
    if (id >= 145 && id <= 153) return jni_get_field(true);
    if (id >= 154 && id <= 162) return jni_set_field(true);
    if (id >= 175 && id <= 182) {
        static const uint8_t esz[8] = { 1, 1, 2, 2, 4, 8, 4, 8 };
        a32x_note(A32X_JARRAY, (uint64_t)a[1] * esz[id - 175]);
        return to_h(tl_jni_new_prim_array("ZBCSIJFD"[id - 175], a[1]));
    }
    if (id >= 183 && id <= 190) return jni_get_elements(a[1], a[2]);
    if (id >= 191 && id <= 198) return jni_release_elements(a[1], a[2], a[3]);
    if (id >= 199 && id <= 206) return jni_array_region(false);
    if (id >= 207 && id <= 214) return jni_array_region(true);
    switch (id) {
    case J_GetVersion: return 0x00010006;
    case J_FindClass: {
        const char *n = (const char *)host(a[1]);
        jobj *c = n ? tl_jni_class_object(n) : NULL;
        if (!c) tl_log_line("a32: FindClass %s failed", n ? n : "?");
        return to_h(c);
    }
    case 10: return to_h(tl_jni_class_super(from_h(a[1])));           /* GetSuperclass */
    case 11: {                                                        /* IsAssignableFrom */
        jobj *s = from_h(a[1]), *t = from_h(a[2]);
        return s && t && s->kind == TL_K_CLASS && t->kind == TL_K_CLASS && class_is(s->klass.jc, t->klass.jc);
    }
    case 13: tl_jni_set_pending(from_h(a[1])); return 0;              /* Throw */
    case 18:                                                          /* FatalError */
        tl_log_line("a32: JNI FatalError: %s", host(a[1]) ? (const char *)host(a[1]) : "");
        CPU.r[R_PC] = SENTINEL;
        return 0;
    case 19: return 0;                                                /* PushLocalFrame */
    case 20: return a[1];                                             /* PopLocalFrame */
    case 22: pin_h(a[1], false); return 0;                            /* DeleteGlobalRef */
    case 25: return a[1];                                             /* NewLocalRef */
    case 26: return 0;                                                /* EnsureLocalCapacity */
    case 27: {                                                        /* AllocObject */
        jobj *c = from_h(a[1]);
        return c && c->kind == TL_K_CLASS ? to_h(tl_jni_new_object(c->klass.jc)) : 0;
    }
    case 28: return jni_new_object(0);
    case 29: return jni_new_object(1);
    case 30: return jni_new_object(2);
    case 32: {                                                        /* IsInstanceOf */
        jobj *o = from_h(a[1]), *c = from_h(a[2]);
        if (!o) return 1;
        return c && c->kind == TL_K_CLASS && class_is(o->cls, c->klass.jc);
    }
    case J_ExceptionCheck: return tl_jni_pending() ? 1 : 0;
    case J_ExceptionClear: tl_jni_clear(); return 0;
    case J_ExceptionOccurred: return to_h(tl_jni_pending_object());
    case J_NewGlobalRef: pin_h(a[1], true); return a[1];
    case 226: pin_h(a[1], true); return a[1];                         /* NewWeakGlobalRef */
    case 227: pin_h(a[1], false); return 0;                           /* DeleteWeakGlobalRef */
    case J_DeleteLocalRef: free_h(a[1]); return 0;
    case J_IsSameObject: return a[1] == a[2];
    case J_GetObjectClass: {
        jobj *o = from_h(a[1]);
        return o && o->cls && o->cls->mirror ? to_h(o->cls->mirror) : 0;
    }
    case J_GetMethodID:
    case J_GetStaticMethodID: {
        jobj *c = from_h(a[1]);
        const char *nm = (const char *)host(a[2]), *sg = (const char *)host(a[3]);
        if (!c || c->kind != TL_K_CLASS || !nm || !sg) return 0;
        tl_jmeth *m = tl_jni_method(c->klass.jc, nm, sg, id == J_GetStaticMethodID);
        return to_mid(m);
    }
    case J_GetFieldID:
    case J_GetStaticFieldID: {
        jobj *c = from_h(a[1]);
        const char *nm = (const char *)host(a[2]), *sg = (const char *)host(a[3]);
        if (!c || c->kind != TL_K_CLASS || !nm) return 0;
        tl_jfield *f = tl_jni_field(c->klass.jc, nm, sg ? sg : "", id == J_GetStaticFieldID);
        return to_fid(f);
    }
    case J_ThrowNew: {
        jobj *c = from_h(a[1]);
        const char *msg = (const char *)host(a[2]);
        tl_jni_throw(c && c->kind == TL_K_CLASS ? c->klass.jc->name : "java/lang/Error", msg ? msg : "");
        return 0;
    }
    case J_ExceptionDescribe:
        tl_log_line("a32: JNI exception pending");
        return 0;
    case 163: return jni_new_string(a[1], a[2]);                      /* NewString */
    case 164: return utf16_of(tl_jni_string(from_h(a[1])), NULL, 0); /* GetStringLength */
    case 165: case 224: return jni_string_chars(a[1], a[2]);          /* GetStringChars, GetStringCritical */
    case 166: case 225: a32x_free(a[2]); return 0;                    /* ReleaseStringChars, ReleaseStringCritical */
    case J_NewStringUTF: {
        const char *s = (const char *)host(a[1]);
        if (!s) s = "";
        /* Husk's Java has no collector, so every string made here stays: Soccer makes ~3.8k a second (its labels,
         * again each frame), over 1 GiB an hour. A String can't change, so the same text (up to 4 KiB; 64k slots, so
         * fewer collisions push out a text still in use) gets the same object. */
        size_t len = strlen(s);
        if (len <= 4096) {
            enum { NSC = 65536 };
            static jobj *cache[NSC];
            static pthread_mutex_t lk = PTHREAD_MUTEX_INITIALIZER;
            uint32_t h = 2166136261u;
            for (size_t i = 0; i < len; i++) h = (h ^ (uint8_t)s[i]) * 16777619u;
            uint32_t k = h % NSC;
            pthread_mutex_lock(&lk);
            jobj *o = cache[k];
            const char *u = o ? tl_jni_string(o) : NULL;
            if (!(u && !strcmp(u, s))) { o = tl_jni_new_string(s); cache[k] = o; a32x_note(A32X_JSTRING, len); }
            pthread_mutex_unlock(&lk);
            return to_h(o);
        }
        a32x_note(A32X_JSTRING, len);
        return to_h(tl_jni_new_string(s));
    }
    case 168: {                                                       /* GetStringUTFLength */
        const char *u = tl_jni_string(from_h(a[1]));
        return u ? (uint32_t)strlen(u) : 0;
    }
    case J_GetStringUTFChars: {
        jobj *s = from_h(a[1]);
        const char *u = tl_jni_string(s);
        if (!u) return 0;
        size_t n = strlen(u) + 1;
        uint32_t p = a32x_malloc((uint32_t)n);
        if (p) memcpy(host(p), u, n);
        if (a[2]) store8(a[2], 1);
        return p;
    }
    case J_ReleaseStringUTFChars: a32x_free(a[2]); return 0;
    case 220: {                                                       /* GetStringRegion(str, start, len, buf) */
        const char *u = tl_jni_string(from_h(a[1]));
        uint32_t n = utf16_of(u, NULL, 0), start = a[2], len = a[3];
        uint16_t *tmp = calloc(n + 1, 2);
        if (!tmp) return 0;
        utf16_of(u, tmp, n);
        uint8_t *b = host(a[4]);
        if (b && start + len <= n) memcpy(b, tmp + start, (size_t)len * 2);
        free(tmp);
        return 0;
    }
    case 221: {                                                       /* GetStringUTFRegion: characters start..start+len, as UTF-8 */
        const char *u = tl_jni_string(from_h(a[1]));
        uint8_t *b = host(a[4]);
        if (!u || !b) return 0;
        const char *p = u;
        for (uint32_t i = 0; *p && i < a[2]; i++) { p++; while ((*p & 0xC0) == 0x80) p++; }
        const char *e = p;
        for (uint32_t i = 0; *e && i < a[3]; i++) { e++; while ((*e & 0xC0) == 0x80) e++; }
        memcpy(b, p, (size_t)(e - p));
        b[e - p] = 0;
        return 0;
    }
    case J_GetArrayLength: {
        jobj *o = from_h(a[1]);
        if (o && o->kind == TL_K_PRIM_ARRAY) return o->arr.len;
        if (o && o->kind == TL_K_OBJ_ARRAY) return o->oarr.len;
        return 0;
    }
    case 172: {                                                       /* NewObjectArray(len, class, init) */
        jobj *c = from_h(a[2]);
        jobj *arr = tl_jni_new_obj_array(c && c->kind == TL_K_CLASS ? c->klass.jc : tl_jni_class("java/lang/Object"), a[1]);
        jobj *init = from_h(a[3]);
        if (arr && init) for (uint32_t i = 0; i < arr->oarr.len; i++) arr->oarr.v[i] = init;
        return to_h(arr);
    }
    case 173: {                                                       /* GetObjectArrayElement */
        jobj *o = from_h(a[1]);
        return o && o->kind == TL_K_OBJ_ARRAY && a[2] < o->oarr.len ? to_h(o->oarr.v[a[2]]) : 0;
    }
    case 174: {                                                       /* SetObjectArrayElement */
        jobj *o = from_h(a[1]);
        if (o && o->kind == TL_K_OBJ_ARRAY && a[2] < o->oarr.len) o->oarr.v[a[2]] = from_h(a[3]);
        return 0;
    }
    case 222: return jni_get_elements(a[1], a[2]);                    /* GetPrimitiveArrayCritical */
    case 223: return jni_release_elements(a[1], a[2], a[3]);          /* ReleasePrimitiveArrayCritical */
    case J_GetJavaVM: {
        uint32_t *out = (uint32_t *)host(a[1]);
        if (out) *out = JNI_VM;
        return 0;
    }
    case J_RegisterNatives: {
        jobj *c = from_h(a[1]);
        uint32_t tbl = a[2]; int n = (int)a[3];
        if (!c || c->kind != TL_K_CLASS) return -1;
        for (int i = 0; i < n; i++) {
            uint32_t *e = (uint32_t *)host(tbl + (uint32_t)i * 12);
            if (!e) continue;
            const char *nm_ = (const char *)host(e[0]);
            const char *sg = (const char *)host(e[1]);
            tl_jni_register_one(c, nm_, sg, tl_a32_sym_tag(e[2]));
        }
        return 0;
    }
    case 216: return 0;                                               /* UnregisterNatives */
    case 217: case 218: return 0;                                     /* MonitorEnter, MonitorExit */
    case 232: return 1;                                               /* GetObjectRefType: local */
    default:
        tl_log_line("a32: JNI #%d not translated yet", id);
        return 0;
    }
}

/* ------------------------------------------------------------------ ELF32 */

typedef struct {
    uint8_t e[16]; uint16_t type, mach; uint32_t ver, entry, phoff, shoff, flags;
    uint16_t ehsize, phentsize, phnum, shentsize, shnum, shstrndx;
} ehdr32;
typedef struct { uint32_t type, off, vaddr, paddr, filesz, memsz, flags, align; } phdr32;
typedef struct { uint32_t tag, val; } dyn32;
typedef struct { uint32_t name, value, size; uint8_t info, other; uint16_t shndx; } sym32;
typedef struct { uint32_t off, info; } rel32;

static struct a32_mapped {
    tl_lib *L;
    uint32_t strtab, symtab, syment, slide, init, init_array, init_arraysz, nsyms;
    char stem[48];      /* the file name without folder, "lib", extension or -v7 suffix: what dlopen matches */
} M[64];

static uint32_t lookup_one(int i, const char *nm)
{
    uint32_t strtab = M[i].strtab, symtab = M[i].symtab, ent = M[i].syment, slide = M[i].slide;
    uint32_t n = M[i].nsyms ? M[i].nsyms : 65536u;
    for (uint32_t s = 1; s < n; s++) {
        uint8_t *p = host(symtab + s * ent);
        if (!p) break;
        sym32 sy; memcpy(&sy, p, sizeof(sy));
        const char *n2 = sy.name ? (const char *)host(strtab + sy.name) : NULL;
        if (n2 && !strcmp(n2, nm) && sy.shndx) return sy.value + slide;
    }
    return 0;
}
static uint32_t lookup_export(const char *nm)
{
    if (!nm || !nm[0]) return 0;
    for (int i = 0; i < nM; i++) { uint32_t v = lookup_one(i, nm); if (v) return v; }
    return 0;
}
uint32_t tl_a32_lookup(const char *name) { return lookup_export(name); }

/* dlopen/dlsym by library. Haxe (hxcpp) games export hx_set_loader from every plugin library and hand each one the
 * main library's hx_cffi through dlsym(dlopen("lib<name>.so"), "hx_set_loader"). A lookup across all libraries gives
 * the first library's copy every time, so the others never get it and stop at "Could not API alloc_root"
 * (MinoMonsters 2). A handle names one mapped library; a symbol it lacks is still looked up everywhere. */
#define A32_LIB_HANDLE 0x1000u
static void lib_stem(const char *path, char *out, size_t n)
{
    const char *b = path ? strrchr(path, '/') : NULL;
    b = b ? b + 1 : (path ? path : "");
    if (!strncmp(b, "lib", 3)) b += 3;
    size_t k = strcspn(b, ".");
    if (k >= n) k = n - 1;
    memcpy(out, b, k); out[k] = 0;
    static const char *sfx[] = { "-v7a", "-v7", "-x86", "-64" };
    for (size_t j = 0; j < sizeof(sfx) / sizeof(sfx[0]); j++) {
        size_t sl = strlen(sfx[j]);
        if (k > sl && !strcmp(out + k - sl, sfx[j])) { out[k - sl] = 0; break; }
    }
}
uint32_t tl_a32_lib_handle(const char *path)
{
    if (!path || !path[0]) return 0;
    char st[48]; lib_stem(path, st, sizeof(st));
    for (int i = 0; i < nM; i++) if (st[0] && !strcmp(M[i].stem, st)) return A32_LIB_HANDLE + (uint32_t)i;
    return 0;
}
uint32_t tl_a32_lookup_in(uint32_t handle, const char *nm)
{
    if (!nm || !nm[0]) return 0;
    if (handle >= A32_LIB_HANDLE && handle < A32_LIB_HANDLE + (uint32_t)nM) {
        uint32_t v = lookup_one((int)(handle - A32_LIB_HANDLE), nm);
        if (v) return v;
    }
    return lookup_export(nm);
}
uint32_t tl_a32_sentinel(void) { return SENTINEL; }
static void *resolve_imp(const char *name);
uint32_t tl_a32_import(const char *name) { return (uint32_t)(uintptr_t)resolve_imp(name); }

static struct a32_mapped *meta(tl_lib *L)
{
    for (int i = 0; i < nM; i++) if (M[i].L == L) return &M[i];
    return NULL;
}

static uint32_t rd32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static uint16_t rd16(const uint8_t *p) { uint16_t v; memcpy(&v, p, 2); return v; }

static uint32_t gwrite(uint32_t va, const void *src, uint32_t n)
{
    uint8_t *d = host(va); if (!d) return 0; memcpy(d, src, n); return n;
}

bool tl_a32_map(tl_lib *L, const char *name, uint8_t *file, size_t flen)
{
    if (!tl_a32_is_elf(file, flen)) return false;
    if (!Gmem) {
        /* The 4 GiB Husk holds at JIT setup for a JavaScript engine's heap (V8, Dart) is never used by a 32-bit game, and a
         * sideloaded Husk has only ~8 GiB of address space: give it back before the guest space, Jits and threads need theirs */
        husk_release_unused_compressed_heap();
        tl_log_line("a32: released the unused 4 GiB JavaScript heap reservation");
        Gmem = calloc(1, GSIZE);
        if (!Gmem) { tl_log_line("a32: no host memory for the 256 MiB guest space"); return false; }
        trail_install();
        Gcap = GSIZE; Gheap = GHEAP;
        seed_imports();
        /* JNIEnv / JavaVM: pointer to vtable of import-like JNI slots */
        uint32_t env_ptr = JNI_ENV, vt = JNI_ENV + 16;
        uint32_t vm_ptr = JNI_VM, vvt = JNI_VM + 16;
        gwrite(env_ptr, &vt, 4);
        gwrite(vm_ptr, &vvt, 4);
        for (int i = 0; i < 256; i++) {
            uint32_t slot = IMP_BASE + (JNI_SLOT + (uint32_t)i) * IMP_SLOT;
            uint32_t *e = (uint32_t *)host(vt + (uint32_t)i * 4);
            if (e) *e = slot;
        }
        /* JavaVM: DestroyJavaVM 3, AttachCurrentThread 4, DetachCurrentThread 5, GetEnv 6, AttachCurrentThreadAsDaemon 7 */
        for (uint32_t k = 3; k <= 7; k++) {
            uint32_t *ve = (uint32_t *)host(vvt + 4 * k);
            if (ve) *ve = IMP_BASE + (VM_SLOT + k) * IMP_SLOT;
        }
        for (uint32_t s = 0; s < N_SLOTS; s++) {
            uint32_t ins[2] = { 0xEF000000u | SVC_IMPORT | s, 0xE12FFF1Eu };   /* svc; bx lr */
            gwrite(IMP_BASE + s * IMP_SLOT, ins, 8);
        }
        uint32_t ret = 0xEF000000u | SVC_RETURN;
        gwrite(SENTINEL, &ret, 4);
        a32dyn_init(Gmem, (uint32_t)Gcap, dyn_svc);
    }
    ehdr32 eh; memcpy(&eh, file, sizeof(eh));
    if (eh.phoff + (uint32_t)eh.phnum * eh.phentsize > flen) return false;

    uint32_t lo = ~0u, hi = 0;
    for (int i = 0; i < eh.phnum; i++) {
        phdr32 p; memcpy(&p, file + eh.phoff + (size_t)i * eh.phentsize, sizeof(p));
        if (p.type != 1 || !p.memsz) continue;
        if (p.vaddr < lo) lo = p.vaddr;
        if (p.vaddr + p.memsz > hi) hi = p.vaddr + p.memsz;
    }
    if (lo == ~0u) return false;
    uint32_t need = (hi - (lo & ~0xFFFu)) + 0x1000;
    uint32_t base = halloc(need);
    if (!base) { tl_log_line("a32: no guest space for %s", name); return false; }
    uint32_t slide = base - (lo & ~0xFFFu);

    uint32_t dyn_v = 0, dyn_sz = 0, exidx_v = 0, exidx_sz = 0;
    for (int i = 0; i < eh.phnum; i++) {
        phdr32 p; memcpy(&p, file + eh.phoff + (size_t)i * eh.phentsize, sizeof(p));
        if (p.type == 1 && p.filesz) {
            uint32_t va = p.vaddr + slide;
            if (p.off + p.filesz <= flen) gwrite(va, file + p.off, p.filesz);
        } else if (p.type == 2) { dyn_v = p.vaddr + slide; dyn_sz = p.filesz; }
        else if (p.type == 0x70000001u) { exidx_v = p.vaddr + slide; exidx_sz = p.memsz; }   /* PT_ARM_EXIDX */
    }
    if (nGmods < MAX_MODS) {
        Gmods[nGmods].lo = base; Gmods[nGmods].hi = base + need;
        Gmods[nGmods].exidx = exidx_v; Gmods[nGmods].exidx_n = exidx_sz / 8;
        nGmods++;
    }

    uint32_t strtab = 0, symtab = 0, syment = 16, rel = 0, relsz = 0, pltrel = 0, jmprel = 0, pltrelsz = 0;
    uint32_t init = 0, init_array = 0, init_arraysz = 0, soname = 0, nsyms = 0;
    uint32_t needed[32]; int nneeded = 0;
    if (dyn_v && dyn_sz) {
        for (uint32_t o = 0; o + 8 <= dyn_sz; o += 8) {
            dyn32 d; memcpy(&d, host(dyn_v + o), 8);
            if (d.tag == 0) break;
            else if (d.tag == 5) strtab = d.val + slide;
            else if (d.tag == 6) symtab = d.val + slide;
            else if (d.tag == 11) syment = d.val;
            else if (d.tag == 17) rel = d.val + slide;
            else if (d.tag == 18) relsz = d.val;
            else if (d.tag == 20) pltrel = d.val;
            else if (d.tag == 23) jmprel = d.val + slide;
            else if (d.tag == 2) pltrelsz = d.val;
            else if (d.tag == 12) init = d.val + slide;
            else if (d.tag == 25) init_array = d.val + slide;
            else if (d.tag == 27) init_arraysz = d.val;
            else if (d.tag == 14) soname = d.val;
            else if (d.tag == 4) {
                uint32_t *h = (uint32_t *)host(d.val + slide);
                if (h) nsyms = h[1];
            }
            else if (d.tag == 1 && nneeded < 32) needed[nneeded++] = d.val;
        }
    }

    /* relocations */
    uint32_t rels[2] = { rel, jmprel }; uint32_t rsz[2] = { relsz, pltrelsz };
    for (int t = 0; t < 2; t++) {
        for (uint32_t o = 0; o + 8 <= rsz[t]; o += 8) {
            rel32 r; memcpy(&r, host(rels[t] + o), 8);
            uint32_t *loc = (uint32_t *)host(r.off + slide);
            if (!loc) continue;
            int type = (int)(r.info & 0xff), symi = (int)(r.info >> 8);
            uint32_t S = 0;
            const char *nm = NULL;
            if (symi && symtab && strtab) {
                sym32 s; memcpy(&s, host(symtab + (uint32_t)symi * syment), sizeof(s));
                nm = (const char *)host(strtab + s.name);
                if (s.shndx) S = s.value + slide;
                else if (nm && nm[0]) {
                    uint32_t ex = lookup_export(nm);
                    if (ex) S = ex;
                    else {
                        void *im = resolve_imp(nm);
                        S = (uint32_t)(uintptr_t)im;
                    }
                }
            }
            switch (type) {
            case 2:  *loc += S; break;                  /* ABS32 */
            case 3:  *loc += S - (r.off + slide); break; /* REL32 */
            case 21: *loc = S; break;                   /* GLOB_DAT */
            case 22: *loc = S; break;                   /* JUMP_SLOT */
            case 23: *loc += slide; break;              /* RELATIVE */
            default: break;
            }
            (void)pltrel;
        }
    }

    if (nM >= 64) return false;
    M[nM] = (struct a32_mapped){
        .L = L, .strtab = strtab, .symtab = symtab, .syment = syment ? syment : 16,
        .slide = slide, .init = init, .init_array = init_array, .init_arraysz = init_arraysz, .nsyms = nsyms,
    };
    lib_stem(name, M[nM].stem, sizeof(M[nM].stem));
    nM++;
    Gused = true;
    tl_log_line("a32: mapped %s at guest %#x (%u KiB), %d imports", name, base, need / 1024, Gnimp);
    husk_gc_guest32(true);        /* this game's native code holds Java objects only through the handle tables here: safe to collect */
    if (name && (strstr(name, "UnrealEngine3") || strstr(name, "libUE3"))) Gue3 = true;
    (void)nneeded; (void)needed; (void)soname;
    return true;
}

void *tl_a32_sym(tl_lib *L, const char *name)
{
    struct a32_mapped *m = meta(L);
    if (!m || !name) return NULL;
    uint32_t strtab = m->strtab, symtab = m->symtab;
    uint32_t ent = m->syment;
    uint32_t slide = m->slide;
    if (!symtab || !strtab) return NULL;
    uint32_t n = m->nsyms ? m->nsyms : 65536u;
    for (uint32_t i = 1; i < n; i++) {
        uint8_t *p = host(symtab + i * ent);
        if (!p) break;
        sym32 s; memcpy(&s, p, sizeof(s));
        const char *nm = s.name ? (const char *)host(strtab + s.name) : NULL;
        if (nm && !strcmp(nm, name) && s.shndx)
            return tl_a32_sym_tag(s.value + slide);
    }
    return NULL;
}

/* ------------------------------------------------------------------ CPU */

static bool cond_ok(uint32_t cond)
{
    uint32_t n = (CPU.cpsr >> 31) & 1, z = (CPU.cpsr >> 30) & 1, c = (CPU.cpsr >> 29) & 1, v = (CPU.cpsr >> 28) & 1;
    switch (cond) {
    case 0: return z; case 1: return !z; case 2: return c; case 3: return !c;
    case 4: return n; case 5: return !n; case 6: return v; case 7: return !v;
    case 8: return c && !z; case 9: return !c || z;
    case 10: return n == v; case 11: return n != v;
    case 12: return !z && n == v; case 13: return z || n != v;
    case 14: return true; default: return false;
    }
}

static uint32_t ror32(uint32_t x, unsigned n) { n &= 31; return n ? (x >> n) | (x << (32 - n)) : x; }

static uint32_t shift_reg(uint32_t val, int type, unsigned amt, int *carry)
{
    switch (type & 3) {
    case 0: /* LSL */
        if (amt == 0) return val;
        if (amt < 32) { if (carry) *carry = (val >> (32 - amt)) & 1; return val << amt; }
        if (carry) *carry = amt == 32 ? (val & 1) : 0; return 0;
    case 1: /* LSR */
        if (amt == 0) amt = 32;
        if (amt < 32) { if (carry) *carry = (val >> (amt - 1)) & 1; return val >> amt; }
        if (carry) *carry = amt == 32 ? (int)(val >> 31) : 0; return 0;
    case 2: /* ASR */
        if (amt == 0) amt = 32;
        if (amt >= 32) { if (carry) *carry = (int)(val >> 31); return (int32_t)val < 0 ? 0xFFFFFFFFu : 0; }
        if (carry) *carry = (val >> (amt - 1)) & 1; return (uint32_t)((int32_t)val >> amt);
    default:
        if (amt == 0) { if (carry) *carry = val & 1; return ((CPU.cpsr >> 29) & 1) << 31 | (val >> 1); }
        if (carry) *carry = (val >> (amt - 1)) & 1; return ror32(val, amt);
    }
}

static void set_nz(uint32_t x)
{
    CPU.cpsr = (CPU.cpsr & 0x3FFFFFFFu) | (x & 0x80000000u) | (x == 0 ? 0x40000000u : 0);
}
static void set_nzcv_add(uint32_t a, uint32_t b, uint32_t r)
{
    uint32_t c = ((uint64_t)a + b) >> 32, v = (~(a ^ b) & (a ^ r)) >> 31;
    CPU.cpsr = (CPU.cpsr & 0x0FFFFFFFu) | (r & 0x80000000u) | (r == 0 ? 0x40000000u : 0) | (c << 29) | (v << 28);
}
static void set_nzcv_sub(uint32_t a, uint32_t b, uint32_t r)
{
    uint32_t c = a >= b, v = ((a ^ b) & (a ^ r)) >> 31;
    CPU.cpsr = (CPU.cpsr & 0x0FFFFFFFu) | (r & 0x80000000u) | (r == 0 ? 0x40000000u : 0) | (c << 29) | (v << 28);
}

static uint32_t load32(uint32_t a) { uint32_t v = 0; uint8_t *p = host(a); if (p) memcpy(&v, p, 4); return v; }
static uint32_t load16(uint32_t a) { uint16_t v = 0; uint8_t *p = host(a); if (p) memcpy(&v, p, 2); return v; }
static uint32_t load8(uint32_t a) { uint8_t *p = host(a); return p ? *p : 0; }
static void store32(uint32_t a, uint32_t v) { uint8_t *p = host(a); if (p) memcpy(p, &v, 4); }
static void store16(uint32_t a, uint32_t v) { uint8_t *p = host(a); uint16_t x = (uint16_t)v; if (p) memcpy(p, &x, 2); }
static void store8(uint32_t a, uint32_t v) { uint8_t *p = host(a); if (p) *p = (uint8_t)v; }

static uint32_t pc_val(void)
{
    /* After the decoder has already advanced PC to the next instruction. */
    return CPU.r[R_PC] + ((CPU.cpsr & 0x20) ? 2 : 4);
}

/* ------------------------------------------------------------------ crash trail */

/* Each guest thread's last imports, written out if the process takes a fatal signal: an abort or a
 * crash inside the host (a GL driver handed a bad size, an allocation that fails) then names the
 * call that led to it. */
#define TRAIL 24
typedef struct {
    int idx[TRAIL];
    uint32_t a[TRAIL][4], lr[TRAIL];
    unsigned n;
    volatile int inside;   /* the import at n-1 has not returned yet */
    volatile int guest;    /* calls into guest code this thread is in now: 0 once it went back to the host or ended */
} a32_trail;
static a32_trail *Gtrails[64];
static int nGtrails;
static _Thread_local a32_trail *Tt;
static struct sigaction Gold_abrt, Gold_segv;
static volatile int Gdumping;

void tl_log_raw(const char *s, size_t n);   /* husk-tl-load.c: lock-free copy that the attempt log and the app report show */
static void tw(const char *s) { if (s) { size_t n = strlen(s); ssize_t w = write(2, s, n); (void)w; tl_log_raw(s, n); } }
static void tw_hex(uint32_t v)
{
    char b[11] = "0x";
    for (int i = 0; i < 8; i++) b[2 + i] = "0123456789abcdef"[(v >> (28 - 4 * i)) & 15];
    b[10] = 0;
    tw(b);
}
static void tw_dec(int v)
{
    char b[16]; int k = 15; b[k] = 0;
    unsigned u = v < 0 ? (unsigned)-v : (unsigned)v;
    do { b[--k] = (char)('0' + u % 10); u /= 10; } while (u && k);
    if (v < 0 && k) b[--k] = '-';
    tw(b + k);
}
static void trail_body(void);
static void trail_dump(int sig)
{
    if (__atomic_exchange_n(&Gdumping, 1, __ATOMIC_SEQ_CST)) return;
    tw("\na32: fatal signal "); tw_dec(sig); tw("; the last imports of each guest thread (oldest first):\n");
    trail_body();
}
/* Each guest thread's last imports, with write(2) only: safe in a signal handler and in a process whose locks are all held. */
static void trail_body(void)
{
    for (int t = 0; t < nGtrails && t < 64; t++) {
        a32_trail *T = Gtrails[t];
        if (!T || !T->n) continue;
        tw("a32: thread "); tw_dec(t); tw(T == Tt ? " (the one that took the signal)" : "");
        tw(T->inside ? ", stopped inside its last import:\n" : ":\n");
        unsigned first = T->n > TRAIL ? T->n - TRAIL : 0;
        for (unsigned i = first; i < T->n; i++) {
            unsigned s = i % TRAIL;
            int idx = T->idx[s];
            tw("a32:   ");
            if (idx >= (int)JNI_SLOT) { tw("JNI #"); tw_dec(idx - (int)JNI_SLOT); }
            else if (idx >= (int)VM_SLOT) { tw("JavaVM #"); tw_dec(idx - (int)VM_SLOT); }
            else if (idx >= 0 && idx < Gnimp) tw(Gimp_name[idx]);
            else { tw("import #"); tw_dec(idx); }
            tw("("); tw_hex(T->a[s][0]); tw(", "); tw_hex(T->a[s][1]); tw(", "); tw_hex(T->a[s][2]); tw(", "); tw_hex(T->a[s][3]);
            tw(") from "); tw_hex(T->lr[s]); tw("\n");
        }
    }
}
/* A fault inside guest code (Dynarmic's exception or a jump outside guest memory): the registers and this thread's last
 * imports, the call that handed the game a bad pointer is usually among them. The first few only. */
void tl_a32_fault_report(const char *what, const uint32_t *r);
void tl_a32_fault_report(const char *what, const uint32_t *r)
{
    static _Atomic int n;
    if (atomic_fetch_add(&n, 1) >= 6 || !r) return;
    tl_log_line("a32: %s: pc %#x lr %#x sp %#x | r0 %#x r1 %#x r2 %#x r3 %#x r4 %#x r5 %#x r6 %#x r7 %#x r8 %#x r9 %#x r10 %#x r11 %#x r12 %#x",
                what, r[15], r[14], r[13], r[0], r[1], r[2], r[3], r[4], r[5], r[6], r[7], r[8], r[9], r[10], r[11], r[12]);
    a32_trail *T = Tt;
    if (!T || !T->n) return;
    tl_log_line("a32:   this thread's last imports (oldest first):");
    unsigned first = T->n > 12 ? T->n - 12 : 0;
    for (unsigned i = first; i < T->n; i++) {
        unsigned s = i % TRAIL;
        int idx = T->idx[s];
        char nm[112];
        if (idx >= (int)JNI_SLOT) snprintf(nm, sizeof(nm), "JNI #%d", idx - (int)JNI_SLOT);
        else if (idx >= (int)VM_SLOT) snprintf(nm, sizeof(nm), "JavaVM #%d", idx - (int)VM_SLOT);
        else if (idx >= 0 && idx < Gnimp) snprintf(nm, sizeof(nm), "%s", Gimp_name[idx]);
        else snprintf(nm, sizeof(nm), "import #%d", idx);
        tl_log_line("a32:     %s(%#x, %#x, %#x, %#x) from %#x", nm, T->a[s][0], T->a[s][1], T->a[s][2], T->a[s][3], T->lr[s]);
    }
}

static void trail_chain(const struct sigaction *old, int sig, siginfo_t *si, void *uc)
{
    if (old->sa_flags & SA_SIGINFO) { if (old->sa_sigaction) old->sa_sigaction(sig, si, uc); return; }
    if (old->sa_handler == SIG_IGN) return;
    if (old->sa_handler == SIG_DFL) { signal(sig, SIG_DFL); raise(sig); return; }
    old->sa_handler(sig);
}
/* husk-ios-jit.c's trap guard calls this for a SIGTRAP or SIGBUS it does not own: those two are its signals, and
 * a crash on them otherwise leaves no trail. */
void husk_fatal_signal_extra(int sig);
void husk_fatal_signal_extra(int sig) { trail_dump(sig); }
static void trail_signal(int sig, siginfo_t *si, void *uc)
{
    trail_dump(sig);
    trail_chain(sig == SIGABRT ? &Gold_abrt : &Gold_segv, sig, si, uc);
}
/* A game that stops drawing without crashing (Score!: a black screen after 14 frames) says nothing. Every 5 s this
 * looks at the frame count; after 20 s without a new frame it writes, once per stall, what each guest thread is
 * doing: how many imports it made since the last look, whether it is blocked inside one, and its last ones. */
unsigned long husk_unity_frames(void);   /* husk-tl-unity-app.c: the frames the game drew ("alive: N frames"); the java app's own
                                          * tl_javaapp_frames counts Husk's compositor ticks, which go on while the game is stuck */
static unsigned Gstall_seen[64];   /* each trail's count at the watcher's last look (every 5 s) */
static void stall_trail_print(int t, unsigned n);
static void stall_thread_dump(void)
{
    unsigned *seen = Gstall_seen;
    tl_log_line("a32: no new frame for 20 s; what each guest thread is doing:");
    for (int t = 0; t < nGtrails && t < 64; t++) {
        a32_trail *T = Gtrails[t];
        if (!T || !T->n) continue;
        unsigned n = __atomic_load_n(&T->n, __ATOMIC_ACQUIRE), d = n - seen[t];
        if (!d && !T->inside) {   /* a thread of an app that is gone (trails outlive a switch), or one looping in guest code */
            tl_log_line("a32:  thread %d: no imports in the last 5 s (%u in all): in guest code, or ended", t, n);
            continue;
        }
        tl_log_line("a32:  thread %d: %u imports in all, %u lately, %s", t, n, d,
                    T->inside ? "blocked inside its last one:" : d ? "running:" :
                    T->guest ? "in guest code, no imports lately; last ones:" : "out of guest code (done, or back in the host); last ones:");
        stall_trail_print(t, n);
    }
}
/* A game can hang while it still draws: Football Heroes PRO keeps rendering its fade while the thread loading the next
 * scene never finishes, and the frame-based dump above never fires. So each look also follows every guest thread: one
 * that was busy (imports in the 30 s before) and then makes no import for 20 s is reported once, with where it sits,
 * even while frames keep coming. Threads idle from the start (workers parked in a wait) are not, and at most 6 reports
 * are written in a run. */
static unsigned Gq_last[64], Gq_quiet[64], Gq_busy[64];
static unsigned char Gq_said[64];
static int Gq_reports;
static void stall_quiet_threads(void)
{
    for (int t = 0; t < nGtrails && t < 64; t++) {
        a32_trail *T = Gtrails[t];
        if (!T) continue;
        unsigned n = __atomic_load_n(&T->n, __ATOMIC_ACQUIRE);
        if (n != Gq_last[t]) {
            Gq_busy[t] = 6;            /* busy: remembered for 30 s of looks */
            Gq_last[t] = n; Gq_quiet[t] = 0; Gq_said[t] = 0;
            continue;
        }
        if (Gq_busy[t]) Gq_busy[t]--;
        /* a thread out of guest code (its work done and back in the host, or ended) is not stuck: Football Heroes
         * Online's finished loader threads filled all six reports in v20, so a real hang could not have been named */
        if (!T->inside && !T->guest) continue;
        if (++Gq_quiet[t] == 4 && Gq_busy[t] && !Gq_said[t] && Gq_reports < 6) {
            Gq_said[t] = 1; Gq_reports++;
            tl_log_line("a32: thread %d made %u imports, then none for 20 s while frames go on; %s", t, n,
                        T->inside ? "it is blocked inside its last one:" : "it is in guest code (a loop, or a spin wait); its last ones:");
            stall_trail_print(t, n);
        }
    }
}
static void stall_trail_print(int t, unsigned n)
{
    a32_trail *T = Gtrails[t];
    {
        unsigned first = n > TRAIL ? n - TRAIL : 0;   /* all it keeps: a loop longer than 8 imports showed only in part */
        for (unsigned i = first; i < n; i++) {
            unsigned s = i % TRAIL;
            int idx = T->idx[s];
            char nm[112];
            if (idx >= (int)JNI_SLOT) snprintf(nm, sizeof(nm), "JNI #%d", idx - (int)JNI_SLOT);
            else if (idx >= (int)VM_SLOT) snprintf(nm, sizeof(nm), "JavaVM #%d", idx - (int)VM_SLOT);
            else if (idx >= 0 && idx < Gnimp) snprintf(nm, sizeof(nm), "%s", Gimp_name[idx]);
            else snprintf(nm, sizeof(nm), "import #%d", idx);
            tl_log_line("a32:      %s(%#x, %#x, %#x, %#x) from %#x", nm, T->a[s][0], T->a[s][1], T->a[s][2], T->a[s][3], T->lr[s]);
        }
    }
}
static void *stall_watch(void *arg)
{
    (void)arg;
    unsigned long last = ~0ul;
    int still = 0, said = 0;
    for (;;) {
        sleep(5);
        if (!Gused) { last = ~0ul; still = said = 0; continue; }
        if (still + 1 >= 4 && !said) {}   /* the dump below compares with the previous look */
        else for (int t = 0; t < nGtrails && t < 64; t++) if (Gtrails[t]) Gstall_seen[t] = __atomic_load_n(&Gtrails[t]->n, __ATOMIC_ACQUIRE);
        unsigned long gs = atomic_load(&Gguest_swaps);
        unsigned long f = gs ? gs : husk_unity_frames();
        if (f != last) { last = f; still = 0; said = 0; if (f > 30) stall_quiet_threads(); continue; }
        if (++still >= 4 && !said) { said = 1; stall_thread_dump(); }
    }
    return NULL;
}

#if defined(__APPLE__)
/*
 * A freeze that stops everything (Football Heroes PRO and Online mid-match: no frames, no heartbeat line, no stall dump, no
 * crash report) has every thread that logs waiting on a lock. The stall watcher above logs through tl_log_line, so it waits
 * too. This one takes no lock: it reads counters, asks the kernel for every thread's registers, reads their stacks with
 * vm_read_overwrite (a bad frame pointer can not fault it) and writes with write(2). Library names come from a table filled
 * while the game was still running.
 */

typedef struct { uintptr_t lo, hi; char name[48]; } fz_img;
static fz_img Gfz_img[160];
static int nGfz_img;
static uint32_t Gfz_img_seen;

static void fz_images_refresh(void)          /* only while frames advance: dyld's lock is free then */
{
    uint32_t n = _dyld_image_count();
    if (n == Gfz_img_seen) return;
    Gfz_img_seen = n;
    int k = 0;
    for (uint32_t i = 0; i < n && k < (int)(sizeof(Gfz_img) / sizeof(Gfz_img[0])); i++) {
        const struct mach_header_64 *mh = (const struct mach_header_64 *)_dyld_get_image_header(i);
        const char *path = _dyld_get_image_name(i);
        if (!mh || mh->magic != MH_MAGIC_64) continue;
        uintptr_t slide = (uintptr_t)_dyld_get_image_vmaddr_slide(i), lo = 0, hi = 0;
        const struct load_command *lc = (const struct load_command *)(mh + 1);
        for (uint32_t c = 0; c < mh->ncmds; c++, lc = (const struct load_command *)((const char *)lc + lc->cmdsize))
            if (lc->cmd == LC_SEGMENT_64 && !strcmp(((const struct segment_command_64 *)lc)->segname, "__TEXT")) {
                const struct segment_command_64 *sg = (const struct segment_command_64 *)lc;
                lo = (uintptr_t)sg->vmaddr + slide; hi = lo + (uintptr_t)sg->vmsize;
            }
        if (!hi) continue;
        const char *b = path ? strrchr(path, '/') : NULL;
        Gfz_img[k].lo = lo; Gfz_img[k].hi = hi;
        snprintf(Gfz_img[k].name, sizeof(Gfz_img[k].name), "%s", b ? b + 1 : path ? path : "?");
        k++;
    }
    __atomic_store_n(&nGfz_img, k, __ATOMIC_RELEASE);
}
static void tw_hex64(uint64_t v)
{
    char b[19] = "0x"; int k = 2, started = 0;
    for (int i = 15; i >= 0; i--) { int d = (int)((v >> (4 * i)) & 15); if (d || started || i == 0) { b[k++] = "0123456789abcdef"[d]; started = 1; } }
    b[k] = 0; tw(b);
}
static void fz_where(uint64_t a)
{
    a &= 0x0000000FFFFFFFFFull;                  /* no pointer-authentication bits */
    tw_hex64(a);
    int n = __atomic_load_n(&nGfz_img, __ATOMIC_ACQUIRE);
    for (int i = 0; i < n; i++) if (a >= Gfz_img[i].lo && a < Gfz_img[i].hi) {
        tw(" ("); tw(Gfz_img[i].name); tw(" +"); tw_hex64(a - Gfz_img[i].lo); tw(")"); return;
    }
    if (Gmem && a >= (uintptr_t)Gmem && a < (uintptr_t)Gmem + Gcap) { tw(" (guest memory)"); return; }
    { uint8_t *hi = atomic_load_explicit(&Ghi, memory_order_acquire); if (hi && a >= (uintptr_t)hi && a < (uintptr_t)hi + GHI_SIZE) { tw(" (guest memory, second stretch)"); return; } }
}
static bool fz_read(uint64_t at, void *out, size_t n)
{
    vm_size_t got = 0;
    return vm_read_overwrite(mach_task_self(), (vm_address_t)at, n, (vm_address_t)out, &got) == KERN_SUCCESS && got == n;
}
static void fz_dump(int round, unsigned long frames, bool heartbeat)
{
    tw("\n*** FREEZE"); if (round) tw(" (still)");
    if (heartbeat) { tw(": Husk's heartbeat has not run for "); tw_dec(round ? 42 : 12); tw(" s (the game is at frame "); tw_dec((int)frames); tw(")"); }
    else { tw(": no new frame for "); tw_dec(round ? 30 : 10); tw(" s at frame "); tw_dec((int)frames); }
    tw(". Every thread, written without taking any lock:\n");
    thread_act_array_t th = NULL; mach_msg_type_number_t nth = 0;
    if (task_threads(mach_task_self(), &th, &nth) != KERN_SUCCESS) { tw("*** task_threads failed\n"); return; }
    thread_t me = mach_thread_self();
    for (mach_msg_type_number_t i = 0; i < nth; i++) {
        if (th[i] == me) continue;
        thread_extended_info_data_t xi; mach_msg_type_number_t xc = THREAD_EXTENDED_INFO_COUNT;
        bool hx = thread_info(th[i], THREAD_EXTENDED_INFO, (thread_info_t)&xi, &xc) == KERN_SUCCESS;
        tw("*** thread "); tw_dec((int)i);
        if (hx && xi.pth_name[0]) { tw(" '"); xi.pth_name[sizeof(xi.pth_name) - 1] = 0; tw(xi.pth_name); tw("'"); }
        if (hx) {
            static const char *rs[] = { "?", "running", "stopped", "waiting", "uninterruptible", "halted" };
            tw(" "); tw(xi.pth_run_state >= 1 && xi.pth_run_state <= 5 ? rs[xi.pth_run_state] : "?");
            tw(", cpu "); tw_dec((int)((xi.pth_user_time + xi.pth_system_time) / 1000000)); tw(" ms");
        }
        arm_thread_state64_t ts; mach_msg_type_number_t sc = ARM_THREAD_STATE64_COUNT;
        if (thread_get_state(th[i], ARM_THREAD_STATE64, (thread_state_t)&ts, &sc) != KERN_SUCCESS) { tw(": no registers\n"); continue; }
        uint64_t pc = (uint64_t)__darwin_arm_thread_state64_get_pc(ts), lr = (uint64_t)__darwin_arm_thread_state64_get_lr(ts);
        uint64_t fp = (uint64_t)__darwin_arm_thread_state64_get_fp(ts);
        tw("\n***   pc "); fz_where(pc); tw("\n***   lr "); fz_where(lr); tw("\n");
        for (int d = 0; d < 24 && fp && !(fp & 7); d++) {
            uint64_t fr[2];
            if (!fz_read(fp, fr, sizeof(fr)) || !fr[1]) break;
            tw("***   <- "); fz_where(fr[1]); tw("\n");
            if ((fr[0] & 0x0000000FFFFFFFFFull) <= fp) break;
            fp = fr[0] & 0x0000000FFFFFFFFFull;
        }
    }
    for (mach_msg_type_number_t i = 0; i < nth; i++) mach_port_deallocate(mach_task_self(), th[i]);
    mach_port_deallocate(mach_task_self(), me);
    vm_deallocate(mach_task_self(), (vm_address_t)th, nth * sizeof(thread_t));
    tw("*** the game's threads, their last imports (oldest first):\n");
    trail_body();
    tw("*** end of freeze report\n");
}
/* Two ways a freeze shows: the game draws no new frame, or the game goes on drawing while the rest stops. Football Heroes
 * Online on the phone: the picture and taps stuck, no heartbeat line after the last one, and no "*** FREEZE" either, as the
 * game's own thread was still swapping (its Java side, the views and the heartbeat waited on something). So the heartbeat's
 * rounds are watched too: none for 12 s (it runs every 3 s at most) is reported the same way, unless a no-frame report has
 * already been written for this freeze. */
unsigned long husk_heartbeat_rounds(void);   /* husk-tl-unity-app.c */
int tl_audio_players_open(void);             /* husk-tl-dvm-audio.c: MediaPlayers playing (an intro movie's sound) */
static void *freeze_watch(void *arg)
{
    (void)arg;
    pthread_setname_np("husk-freeze-watch");
    unsigned long last = ~0ul, hb_last = 0;
    int still = 0, said = 0, hb_still = 0, hb_said = 0;
    for (;;) {
        sleep(1);
        unsigned long gs = atomic_load(&Gguest_swaps);
        unsigned long f = gs ? gs : husk_unity_frames();
        unsigned long hb = husk_heartbeat_rounds();
        if (hb != hb_last) { hb_last = hb; hb_still = hb_said = 0; }
        else if (hb && f >= 30) {
            ++hb_still;
            if (said == 0 && ((hb_still == 12 && hb_said == 0) || (hb_still == 42 && hb_said == 1))) fz_dump(hb_said++, f, true);
        }
        if (f != last) { last = f; still = said = 0; if (!hb_still) fz_images_refresh(); continue; }
        if (f < 30) continue;                    /* still loading */
        ++still;
        /* a movie: Husk shows no video picture, so the game draws nothing while its sound plays; a minute before a report */
        int first = tl_audio_players_open() > 0 ? 60 : 10;
        if ((still == first && said == 0) || (still == first + 20 && said == 1)) fz_dump(said++, f, false);
    }
    return NULL;
}
#endif

static void trail_install_once(void)
{
    {
        pthread_t th;
        pthread_attr_t at; pthread_attr_init(&at); pthread_attr_setdetachstate(&at, PTHREAD_CREATE_DETACHED);
        if (pthread_create(&th, &at, stall_watch, NULL) != 0) tl_log_line("a32: no stall watcher (pthread_create failed)");
#if defined(__APPLE__)
        if (pthread_create(&th, &at, freeze_watch, NULL) != 0) tl_log_line("a32: no freeze watcher (pthread_create failed)");
#endif
        pthread_attr_destroy(&at);
    }
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_sigaction = trail_signal;
    sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGABRT, &sa, &Gold_abrt);
    sigaction(SIGSEGV, &sa, &Gold_segv);
}
static void trail_install(void)
{
    static pthread_once_t once = PTHREAD_ONCE_INIT;
    pthread_once(&once, trail_install_once);
}
static a32_trail *trail_me(void)
{
    if (Tt) return Tt;
    a32_trail *T = calloc(1, sizeof(*T));
    if (!T) return NULL;
    pthread_mutex_lock(&Gtab_lk);
    if (nGtrails < 64) Gtrails[nGtrails++] = T;
    pthread_mutex_unlock(&Gtab_lk);
    Tt = T;
    return T;
}

static void do_import_inner(int idx);
/* The game code that called the import now running on this thread (its return address), for the Java allocation sampler in
 * husk-tl-jni.c: a String made by NewStringUTF is charged to the line of the game that asked for it. */
static _Thread_local uint32_t t_imp_lr;
uint32_t tl_a32_import_caller(void) { return t_imp_lr; }
/* "lib N +off" for a guest address in a mapped library, or the bare address */
const char *tl_a32_where(uint32_t va, char *buf, size_t n)
{
    int m = mod_of(va);
    if (m >= 0) snprintf(buf, n, "lib %d +%#x", m, va - Gmods[m].lo);
    else snprintf(buf, n, "%#x", va);
    return buf;
}
static void do_import(int idx)
{
    a32_trail *T = trail_me();
    if (T) {
        unsigned s = T->n % TRAIL;
        T->idx[s] = idx;
        T->a[s][0] = CPU.r[0]; T->a[s][1] = CPU.r[1]; T->a[s][2] = CPU.r[2]; T->a[s][3] = CPU.r[3];
        T->lr[s] = CPU.r[R_LR];
        T->inside = 1;
        __atomic_store_n(&T->n, T->n + 1, __ATOMIC_RELEASE);
    }
    uint32_t outer = t_imp_lr;
    t_imp_lr = CPU.r[R_LR] & ~1u;
    do_import_inner(idx);
    t_imp_lr = outer;
    if (T) T->inside = 0;
}

static void do_import_inner(int idx)
{
    if (idx >= (int)VM_SLOT && idx < (int)JNI_SLOT) {
        /* JavaVM: AttachCurrentThread(4), GetEnv(6) and AttachCurrentThreadAsDaemon(7) hand out the one JNIEnv */
        int k = idx - (int)VM_SLOT;
        uint32_t *out = (uint32_t *)host(CPU.r[1]);
        if (out && (k == 4 || k == 6 || k == 7)) *out = JNI_ENV;
        CPU.r[0] = 0;
        CPU.r[R_PC] = CPU.r[R_LR];
        return;
    }
    /* return to the caller unless the handler ends the call (abort, exit, FatalError) or moves it (longjmp) */
    CPU.r[R_PC] = CPU.r[R_LR];
    if (idx >= (int)JNI_SLOT) {
        /* JNI: r0 = env, r1.. args. id = idx - JNI_SLOT */
        uint32_t args[8] = { CPU.r[0], CPU.r[1], CPU.r[2], CPU.r[3], load32(CPU.r[R_SP]), load32(CPU.r[R_SP]+4), load32(CPU.r[R_SP]+8), load32(CPU.r[R_SP]+12) };
        CPU.r[0] = jcall(idx - (int)JNI_SLOT, args);
        return;
    }
    if (idx < 0 || idx >= Gnimp) return;
    if (Gimp_kind[idx] == 1) {
        ((a32x_fn)Gimp_fn[idx])(&CPU, Gimp_data[idx]);
        return;
    }
    const char *nm = Gimp_name[idx];
    uint32_t r0 = CPU.r[0], r1 = CPU.r[1], r2 = CPU.r[2], r3 = CPU.r[3];
    typedef uint32_t (*f3)(uint32_t, uint32_t, uint32_t);
    typedef uint32_t (*f1)(uint32_t);
    typedef uint32_t (*imp4)(uint32_t, uint32_t, uint32_t, uint32_t);
    typedef void (*f0)(void);
    if (!strncmp(nm, "egl", 3)) CPU.r[0] = wrap_egl(nm, r0, r1, r2, r3);
    else if (!strcmp(nm, "memcpy") || !strcmp(nm, "memmove") || !strcmp(nm, "memset")
             || !strncmp(nm, "__aeabi_memcpy", 14) || !strncmp(nm, "__aeabi_memmove", 15))
        CPU.r[0] = ((f3)Gimp_fn[idx])(r0, r1, r2);
    else if (!strcmp(nm, "strlen")) CPU.r[0] = ((f1)Gimp_fn[idx])(r0);
    else if (!strcmp(nm, "strcmp") || !strcmp(nm, "memcmp"))
        CPU.r[0] = (uint32_t)((int (*)(uint32_t, uint32_t, uint32_t))Gimp_fn[idx])(r0, r1, r2);
    else if (!strcmp(nm, "malloc")) CPU.r[0] = ((f1)Gimp_fn[idx])(r0);
    else if (!strcmp(nm, "free")) ((f1)Gimp_fn[idx])(r0);
    else if (!strcmp(nm, "calloc")) CPU.r[0] = ((f3)Gimp_fn[idx])(r0, r1, 0);
    else if (!strcmp(nm, "abort") || !strcmp(nm, "__stack_chk_fail")) ((f0)Gimp_fn[idx])();
    else if (!strncmp(nm, "__android_log", 13)) CPU.r[0] = (uint32_t)wrap_log((int)r0, r1, r2);
    else {
        void *h = Gimp_fn[idx];
        if (h && h != wrap_abort) CPU.r[0] = ((imp4)h)(r0, r1, r2, r3);
        else tl_log_line("a32: import %s unhooked", nm);
    }
}

/* An svc from guest code running on Dynarmic: an import slot, the return sentinel, or a system call. */
static bool dyn_svc(uint32_t swi)
{
    if (swi == SVC_RETURN) return true;
    if (swi & SVC_IMPORT) {
        if (tl_a32_quitting()) { CPU.r[0] = 0; CPU.r[R_PC] = SENTINEL; return true; }
        do_import((int)(swi & ~SVC_IMPORT));
        return CPU.r[R_PC] == SENTINEL;
    }
    if (++Gunk < 8) tl_log_line("a32: svc #%u (system call %u) from guest code", swi, CPU.r[7]);
    CPU.r[0] = (uint32_t)-38;   /* -ENOSYS */
    return false;
}

static int exec_arm(uint32_t insn);
static int exec_thumb(void);

/* 32-bit Thumb first half: 11101…, 11110…, or 1111100x / 1111101x (F800–FBFF).
 * 0xFCxx–0xFFxx is the second half of BL, not a new 32-bit insn. */
static int thumb_is_32(uint16_t h)
{
    if ((h & 0xF800) == 0xE800 || (h & 0xF800) == 0xF000) return 1;
    if ((h & 0xFC00) == 0xF800) return 1;
    return 0;
}
static int thumb_width(uint32_t pc)
{
    return thumb_is_32((uint16_t)load16(pc)) ? 4 : 2;
}

static int it_advance_and_skip(uint32_t pc)
{
    if (!ITn) return 0;
    int skip = !cond_ok(ITcond);
    ITn--;
    if (ITn) {
        ITcond = (uint8_t)((ITcond & 0xE) | ((ITmask >> 4) & 1));
        ITmask = (uint8_t)(ITmask << 1);
    }
    if (!skip) return 0;
    CPU.r[R_PC] = pc + (uint32_t)thumb_width(pc);
    return 1;
}

static int exec_one(void)
{
    uint32_t pc = CPU.r[R_PC];
    if (pc == SENTINEL || pc == 0) return 0;
    if (pc >= IMP_BASE && pc < JNI_ENV) {
        if (tl_a32_quitting()) { CPU.r[0] = 0; CPU.r[R_PC] = SENTINEL; return 0; }
        int idx = (int)((pc - IMP_BASE) / IMP_SLOT);
        do_import(idx);
        return 1;
    }
    if (CPU.cpsr & 0x20) {
        if (it_advance_and_skip(pc)) { Gunk = 0; return 1; }
        int before = Gunk;
        int r = exec_thumb();
        if (r && Gunk == before) Gunk = 0;
        return r;
    }
    uint32_t insn = load32(pc);
    CPU.r[R_PC] = pc + 4;
    int before = Gunk;
    int r = exec_arm(insn);
    if (r && Gunk == before) Gunk = 0;
    return r;
}

static int exec_arm(uint32_t insn)
{
    unsigned cond = insn >> 28;
    if (cond != 0xE && cond != 0xF && !cond_ok(cond)) return 1;
    /* branch */
    if ((insn & 0x0E000000u) == 0x0A000000u && cond != 0xF) {
        int32_t off = ((int32_t)(insn << 8) >> 6);
        if (insn & (1u << 24)) CPU.r[R_LR] = CPU.r[R_PC];
        CPU.r[R_PC] = (pc_val() + (uint32_t)off) & ~1u;
        return 1;
    }
    /* bx / blx reg */
    if ((insn & 0x0FFFFFF0u) == 0x012FFF10u) {
        uint32_t t = CPU.r[insn & 15];
        if ((insn & 0xF0) == 0x30) CPU.r[R_LR] = CPU.r[R_PC]; /* blx */
        CPU.cpsr = (CPU.cpsr & ~0x20u) | ((t & 1) << 5);
        CPU.r[R_PC] = t & ~1u;
        return 1;
    }
    /* blx imm */
    if ((insn & 0xFE000000u) == 0xFA000000u) {
        int32_t off = ((int32_t)(insn << 8) >> 6) | ((insn >> 23) & 2);
        CPU.r[R_LR] = CPU.r[R_PC];
        CPU.cpsr |= 0x20;
        CPU.r[R_PC] = (pc_val() + (uint32_t)off) & ~1u;
        return 1;
    }
    /* svc: Linux syscalls are not implemented; counting them as success reset the
     * stuck-insn abort and left constructors spinning for minutes. */
    if ((insn & 0x0F000000u) == 0x0F000000u) {
        if (++Gunk < 8) tl_log_line("a32: svc #%u", insn & 0xFFFFFFu);
        if (Gunk > 32) { CPU.r[R_PC] = SENTINEL; return 0; }
        return 1;
    }
    /* ldr/str */
    if ((insn & 0x0C000000u) == 0x04000000u) {
        int rn = (insn >> 16) & 15, rd = (insn >> 12) & 15;
        int p = (insn >> 24) & 1, u = (insn >> 23) & 1, b = (insn >> 22) & 1, w = (insn >> 21) & 1, l = (insn >> 20) & 1;
        uint32_t off, base = (rn == 15) ? pc_val() : CPU.r[rn];
        if (insn & (1u << 25)) {
            unsigned sh = (insn >> 5) & 3, amt = (insn >> 7) & 31;
            off = shift_reg(CPU.r[insn & 15], (int)sh, amt, NULL);
        } else off = insn & 0xFFF;
        uint32_t addr = p ? (u ? base + off : base - off) : base;
        if (l) {
            uint32_t v = b ? load8(addr) : load32(addr);
            if (rd == 15) { CPU.cpsr = (CPU.cpsr & ~0x20u) | ((v & 1) << 5); CPU.r[R_PC] = v & ~1u; }
            else CPU.r[rd] = v;
        } else {
            uint32_t v = (rd == 15) ? pc_val() : CPU.r[rd];
            if (b) store8(addr, v); else store32(addr, v);
        }
        if (!p) addr = u ? base + off : base - off;
        if ((!p || w) && rn != 15) CPU.r[rn] = addr;
        return 1;
    }
    /* extra ld/st half */
    if ((insn & 0x0E000090u) == 0x00000090u && ((insn >> 5) & 3)) {
        int rn = (insn >> 16) & 15, rd = (insn >> 12) & 15;
        int p = (insn >> 24) & 1, u = (insn >> 23) & 1, w = (insn >> 21) & 1, l = (insn >> 20) & 1;
        int op = (insn >> 5) & 3;
        uint32_t off = (insn & (1u << 22)) ? ((insn >> 4) & 0xF0) | (insn & 0xF) : CPU.r[insn & 15];
        uint32_t base = (rn == 15) ? pc_val() : CPU.r[rn];
        uint32_t addr = p ? (u ? base + off : base - off) : base;
        if (l) {
            if (op == 1) CPU.r[rd] = load16(addr);
            else if (op == 2) CPU.r[rd] = (int32_t)(int8_t)load8(addr);
            else CPU.r[rd] = (int32_t)(int16_t)load16(addr);
        } else if (op == 1) store16(addr, CPU.r[rd]);
        if (!p) addr = u ? base + off : base - off;
        if ((!p || w) && rn != 15) CPU.r[rn] = addr;
        return 1;
    }
    /* ldm/stm */
    if ((insn & 0x0E000000u) == 0x08000000u) {
        int rn = (insn >> 16) & 15, p = (insn >> 24) & 1, u = (insn >> 23) & 1, w = (insn >> 21) & 1, l = (insn >> 20) & 1;
        uint32_t addr = CPU.r[rn], list = insn & 0xFFFF;
        int n = 0; for (int i = 0; i < 16; i++) if (list & (1u << i)) n++;
        uint32_t start = u ? (p ? addr + 4 : addr) : (p ? addr - (uint32_t)n * 4 : addr - (uint32_t)n * 4 + 4);
        if (!u && p) start = addr - (uint32_t)n * 4;
        if (!u && !p) start = addr - (uint32_t)n * 4 + 4;
        if (u && p) start = addr + 4;
        if (u && !p) start = addr;
        uint32_t a = start;
        for (int i = 0; i < 16; i++) if (list & (1u << i)) {
            if (l) {
                uint32_t v = load32(a);
                if (i == 15) { CPU.cpsr = (CPU.cpsr & ~0x20u) | ((v & 1) << 5); CPU.r[15] = v & ~1u; }
                else CPU.r[i] = v;
            } else store32(a, CPU.r[i]);
            a += 4;
        }
        if (w) CPU.r[rn] = u ? CPU.r[rn] + (uint32_t)n * 4 : CPU.r[rn] - (uint32_t)n * 4;
        return 1;
    }
    /* mul */
    if ((insn & 0x0FC000F0u) == 0x00000090u) {
        int rd = (insn >> 16) & 15, rn = (insn >> 12) & 15, rs = (insn >> 8) & 15, rm = insn & 15;
        uint32_t r = CPU.r[rm] * CPU.r[rs] + ((insn & (1u << 21)) ? CPU.r[rn] : 0);
        CPU.r[rd] = r; if (insn & (1u << 20)) set_nz(r); return 1;
    }
    /* data processing */
    if ((insn & 0x0C000000u) == 0) {
        int opc = (insn >> 21) & 15, s = (insn >> 20) & 1, rn = (insn >> 16) & 15, rd = (insn >> 12) & 15;
        int carry = (CPU.cpsr >> 29) & 1;
        uint32_t op2, a = (rn == 15) ? pc_val() : CPU.r[rn];
        if (insn & (1u << 25)) {
            unsigned rot = ((insn >> 8) & 15) * 2;
            op2 = ror32(insn & 0xFF, rot);
            if (rot) carry = (int)(op2 >> 31);
        } else {
            unsigned sh = (insn >> 5) & 3, rm = insn & 15;
            uint32_t val = (rm == 15) ? pc_val() : CPU.r[rm];
            unsigned amt = (insn & (1u << 4)) ? (CPU.r[(insn >> 8) & 15] & 0xFF) : ((insn >> 7) & 31);
            op2 = shift_reg(val, (int)sh, amt, &carry);
        }
        uint32_t r = 0; int logic = 0;
        switch (opc) {
        case 0: r = a & op2; logic = 1; break;
        case 1: r = a ^ op2; logic = 1; break;
        case 2: r = a - op2; if (s) set_nzcv_sub(a, op2, r); break;
        case 3: r = op2 - a; if (s) set_nzcv_sub(op2, a, r); break;
        case 4: r = a + op2; if (s) set_nzcv_add(a, op2, r); break;
        case 5: r = a + op2 + ((CPU.cpsr >> 29) & 1); if (s) set_nzcv_add(a, op2, r); break;
        case 6: r = a - op2 - !((CPU.cpsr >> 29) & 1); if (s) set_nzcv_sub(a, op2, r); break;
        case 7: r = op2 - a - !((CPU.cpsr >> 29) & 1); break;
        case 8: r = a & op2; logic = 1; rd = 16; break; /* TST */
        case 9: r = a ^ op2; logic = 1; rd = 16; break;
        case 10: r = a - op2; if (s) set_nzcv_sub(a, op2, r); rd = 16; break;
        case 11: r = a + op2; if (s) set_nzcv_add(a, op2, r); rd = 16; break;
        case 12: r = a | op2; logic = 1; break;
        case 13: r = op2; logic = 1; break;
        case 14: r = a & ~op2; logic = 1; break;
        case 15: r = ~op2; logic = 1; break;
        }
        if (rd < 16) {
            if (rd == 15) { CPU.cpsr = (CPU.cpsr & ~0x20u) | ((r & 1) << 5); CPU.r[15] = r & ~1u; }
            else CPU.r[rd] = r;
        }
        if (s && logic) { set_nz(r); CPU.cpsr = (CPU.cpsr & ~(1u << 29)) | ((uint32_t)carry << 29); }
        return 1;
    }
    /* movw / movt */
    if ((insn & 0x0FF00000u) == 0x03000000u || (insn & 0x0FF00000u) == 0x03400000u) {
        int rd = (insn >> 12) & 15;
        uint32_t imm = (insn & 0xFFF) | ((insn >> 4) & 0xF000);
        if ((insn & 0x0FF00000u) == 0x03400000u) CPU.r[rd] = (CPU.r[rd] & 0xFFFF) | (imm << 16);
        else CPU.r[rd] = imm;
        return 1;
    }
    if (++Gunk < 8) tl_log_line("a32: arm %#x at %#x not translated", insn, CPU.r[R_PC] - 4);
    if (Gunk > 32) { CPU.r[R_PC] = SENTINEL; return 0; }
    return 1;
}

static int exec_thumb(void)
{
    uint32_t pc = CPU.r[R_PC];
    uint16_t h = (uint16_t)load16(pc);
    /* 32-bit thumb */
    if (thumb_is_32(h)) {
        uint16_t l = (uint16_t)load16(pc + 2);
        uint32_t w = ((uint32_t)h << 16) | l;
        CPU.r[R_PC] = pc + 4;
        /* bl / blx */
        if ((h & 0xF800) == 0xF000 && ((l & 0xC000) == 0xC000 || (l & 0xD000) == 0xC000)) {
            uint32_t s = (h >> 10) & 1, j1 = (l >> 13) & 1, j2 = (l >> 11) & 1;
            uint32_t i1 = !(j1 ^ s), i2 = !(j2 ^ s);
            int32_t off = (int32_t)((s << 24) | (i1 << 23) | (i2 << 22) | ((h & 0x3FF) << 12) | ((l & 0x7FF) << 1));
            off = (off << 7) >> 7;
            CPU.r[R_LR] = (pc + 4) | 1;
            if (!(l & (1u << 12))) { CPU.cpsr &= ~0x20u; CPU.r[R_PC] = (pc + 4 + (uint32_t)off) & ~3u; }
            else CPU.r[R_PC] = (pc + 4 + (uint32_t)off) & ~1u;
            return 1;
        }
        /* b.w */
        if ((h & 0xF800) == 0xF000 && (l & 0xD000) == 0x9000) {
            uint32_t s = (h >> 10) & 1, j1 = (l >> 13) & 1, j2 = (l >> 11) & 1;
            uint32_t i1 = !(j1 ^ s), i2 = !(j2 ^ s);
            int32_t off = (int32_t)((s << 24) | (i1 << 23) | (i2 << 22) | ((h & 0x3FF) << 12) | ((l & 0x7FF) << 1));
            off = (off << 7) >> 7;
            CPU.r[R_PC] = (pc + 4 + (uint32_t)off) & ~1u;
            return 1;
        }
        /* movw/movt */
        if ((h & 0xFBF0) == 0xF240 || (h & 0xFBF0) == 0xF2C0) {
            int rd = (l >> 8) & 0xF;
            uint32_t imm = ((h & 0xF) << 12) | ((h & 0x0400) << 1) | ((l >> 4) & 0xF00) | (l & 0xFF);
            if (h & 0x0080) CPU.r[rd] = (CPU.r[rd] & 0xFFFF) | (imm << 16);
            else CPU.r[rd] = imm;
            return 1;
        }
        /* ldr.w [pc, #imm] */
        if ((h & 0xFF7F) == 0xF85F) {
            int rt = (l >> 12) & 0xF; uint32_t imm = l & 0xFFF;
            uint32_t addr = (pc + 4) & ~3u;
            addr = (h & 0x80) ? addr + imm : addr - imm;
            CPU.r[rt] = load32(addr);
            return 1;
        }
        /* dmb / dsb / isb */
        if ((h & 0xFFF0) == 0xF3B0) return 1;
        /* ldrd / strd  1110100 P U 1 W L Rn */
        if ((h & 0xFE40) == 0xE840) {
            int rn = h & 0xF, P = (h >> 8) & 1, U = (h >> 7) & 1, W = (h >> 5) & 1, Lbit = (h >> 4) & 1;
            int rt = (l >> 12) & 0xF, rt2 = (l >> 8) & 0xF;
            uint32_t imm = (uint32_t)(l & 0xFF) * 4, base = CPU.r[rn];
            uint32_t addr = P ? (U ? base + imm : base - imm) : base;
            if (Lbit) { CPU.r[rt] = load32(addr); CPU.r[rt2] = load32(addr + 4); }
            else { store32(addr, CPU.r[rt]); store32(addr + 4, CPU.r[rt2]); }
            if ((!P || W) && rn != 15) CPU.r[rn] = U ? base + imm : base - imm;
            return 1;
        }
        /* ldmia/stmia.w 1110100010WL, ldmdb/stmdb.w 1110100100WL (push.w / pop.w) */
        if ((h & 0xFF80) == 0xE880 || (h & 0xFF80) == 0xE900) {
            int rn = h & 0xF, W = (h >> 5) & 1, Lbit = (h >> 4) & 1, up = ((h & 0xFF80) == 0xE880);
            uint32_t list = l, n = 0;
            for (int i = 0; i < 16; i++) if (list & (1u << i)) n++;
            uint32_t a = up ? CPU.r[rn] : CPU.r[rn] - n * 4;
            for (int i = 0; i < 16; i++) if (list & (1u << i)) {
                if (Lbit) {
                    uint32_t v = load32(a);
                    if (i == 15) { CPU.cpsr = (CPU.cpsr & ~0x20u) | ((v & 1) << 5); CPU.r[15] = v & ~1u; }
                    else CPU.r[i] = v;
                } else store32(a, CPU.r[i]);
                a += 4;
            }
            if (W) CPU.r[rn] = up ? CPU.r[rn] + n * 4 : CPU.r[rn] - n * 4;
            return 1;
        }
        /* ldr/str.w [Rn, Rm, lsl #shift]  (bit7 of hw1 clear) */
        if ((h & 0xFE80) == 0xF800 && (l & 0x0FC0) == 0) {
            int rn = h & 0xF, rt = (l >> 12) & 0xF, rm = l & 0xF;
            int Lbit = (h >> 4) & 1, size = (h >> 5) & 3, sh = (l >> 4) & 3;
            uint32_t addr = CPU.r[rn] + (CPU.r[rm] << sh);
            if (Lbit) {
                if (size == 2) CPU.r[rt] = load32(addr);
                else if (size == 1) CPU.r[rt] = load16(addr);
                else CPU.r[rt] = load8(addr);
            } else {
                if (size == 2) store32(addr, CPU.r[rt]);
                else if (size == 1) store16(addr, CPU.r[rt]);
                else store8(addr, CPU.r[rt]);
            }
            return 1;
        }
        /* ldr/str.w [Rn, #imm12]  (bit7 of hw1 set: F88..F8D) */
        if ((h & 0xFE80) == 0xF880) {
            int rn = h & 0xF, rt = (l >> 12) & 0xF, Lbit = (h >> 4) & 1;
            uint32_t imm = l & 0xFFF, addr = CPU.r[rn] + imm;
            int size = (h >> 5) & 3;
            if (Lbit) {
                if (size == 2) CPU.r[rt] = load32(addr);
                else if (size == 1) CPU.r[rt] = load16(addr);
                else CPU.r[rt] = load8(addr);
            } else {
                if (size == 2) store32(addr, CPU.r[rt]);
                else if (size == 1) store16(addr, CPU.r[rt]);
                else store8(addr, CPU.r[rt]);
            }
            return 1;
        }
        /* data-processing w/ modified imm */
        if ((h & 0xFA00) == 0xF000) {
            int rd = (l >> 8) & 0xF, rn = h & 0xF, op = (h >> 4) & 0xF;
            uint32_t imm8 = l & 0xFF, i = (h >> 10) & 1, imm3 = (l >> 12) & 7;
            uint32_t imm12 = (i << 11) | (imm3 << 8) | imm8, op2;
            if ((imm12 >> 10) == 0) {
                unsigned t = (imm12 >> 8) & 3;
                if (t == 0) op2 = imm8;
                else if (t == 1) op2 = imm8 | (imm8 << 16);
                else if (t == 2) op2 = (imm8 << 8) | (imm8 << 24);
                else op2 = imm8 * 0x01010101u;
            } else {
                unsigned rot = (imm12 >> 7) & 0x1F; uint32_t un = (1u << 7) | (imm12 & 0x7F);
                op2 = ror32(un, rot);
            }
            uint32_t a = CPU.r[rn], r = 0;
            if (op == 2) r = a - op2;
            else if (op == 4) r = a + op2;
            else if (op == 0) r = a & op2;
            else if (op == 8) r = a ^ op2;
            else if (op == 10) r = a | op2;
            else if (op == 13) r = op2; /* MOV */
            else if (op == 3) r = op2 - a;
            else { tl_log_line("a32: thumb2 dp op %d at %#x", op, pc); r = op2; }
            if (rd != 15) CPU.r[rd] = r;
            return 1;
        }
        if (++Gunk < 8) tl_log_line("a32: thumb32 %#x at %#x not translated", w, pc);
        if (Gunk > 32) { CPU.r[R_PC] = SENTINEL; return 0; }
        return 1;
    }
    CPU.r[R_PC] = pc + 2;
    /* cbz / cbnz */
    if ((h & 0xF500) == 0xB100) {
        int rn = h & 7, nz = (h >> 11) & 1;
        uint32_t imm = (uint32_t)(((h >> 3) & 0x1F) | ((h >> 4) & 0x40)) << 1;
        int z = CPU.r[rn] == 0;
        if (nz ? !z : z) CPU.r[R_PC] = pc + 4 + imm;
        return 1;
    }
    /* it */
    if ((h & 0xFF00) == 0xBF00 && (h & 0xF)) {
        ITcond = (uint8_t)((h >> 4) & 0xF);
        ITmask = (uint8_t)((h & 0xF) << 4);
        ITn = 0;
        uint8_t m = (uint8_t)(h & 0xF);
        while (m) { ITn++; m = (uint8_t)((m << 1) & 0xF); }
        return 1;
    }
    /* 16-bit */
    if ((h & 0xF800) == 0x0000 || (h & 0xF800) == 0x0800 || (h & 0xF800) == 0x1000) {
        int rd = h & 7, rm = (h >> 3) & 7, amt = (h >> 6) & 31, op = (h >> 11) & 3;
        int c = 0; CPU.r[rd] = shift_reg(CPU.r[rm], op == 0 ? 0 : op == 1 ? 1 : 2, amt ? amt : (op ? 32 : 0), &c);
        set_nz(CPU.r[rd]); return 1;
    }
    if ((h & 0xFC00) == 0x1800) {
        int rd = h & 7, rn = (h >> 3) & 7, rm = (h >> 6) & 7;
        uint32_t r = (h & 0x200) ? CPU.r[rn] - CPU.r[rm] : CPU.r[rn] + CPU.r[rm];
        if (h & 0x200) set_nzcv_sub(CPU.r[rn], CPU.r[rm], r); else set_nzcv_add(CPU.r[rn], CPU.r[rm], r);
        CPU.r[rd] = r; return 1;
    }
    if ((h & 0xFC00) == 0x1C00) {
        int rd = h & 7, rn = (h >> 3) & 7, imm = (h >> 6) & 7;
        uint32_t r = (h & 0x200) ? CPU.r[rn] - imm : CPU.r[rn] + imm;
        if (h & 0x200) set_nzcv_sub(CPU.r[rn], imm, r); else set_nzcv_add(CPU.r[rn], imm, r);
        CPU.r[rd] = r; return 1;
    }
    if ((h & 0xE000) == 0x2000) {
        int rd = (h >> 8) & 7, imm = h & 0xFF, op = (h >> 11) & 3;
        if (op == 0) { CPU.r[rd] = imm; set_nz(imm); }
        else if (op == 1) { uint32_t r = CPU.r[rd] - imm; set_nzcv_sub(CPU.r[rd], imm, r); }
        else if (op == 2) { uint32_t r = CPU.r[rd] + imm; set_nzcv_add(CPU.r[rd], imm, r); CPU.r[rd] = r; }
        else { uint32_t r = CPU.r[rd] - imm; set_nzcv_sub(CPU.r[rd], imm, r); CPU.r[rd] = r; }
        return 1;
    }
    if ((h & 0xFC00) == 0x4000) {
        int rd = h & 7, rm = (h >> 3) & 7, op = (h >> 6) & 15;
        uint32_t a = CPU.r[rd], b = CPU.r[rm], r = 0;
        switch (op) {
        case 0: r = a & b; break; case 1: r = a ^ b; break;
        case 2: r = shift_reg(a, 0, b & 0xFF, NULL); break;
        case 3: r = shift_reg(a, 1, b & 0xFF, NULL); break;
        case 4: r = shift_reg(a, 2, b & 0xFF, NULL); break;
        case 5: r = a + b + ((CPU.cpsr >> 29) & 1); break;
        case 6: r = a - b - !((CPU.cpsr >> 29) & 1); break;
        case 7: r = shift_reg(a, 3, b & 0xFF, NULL); break;
        case 8: r = a & b; set_nz(r); return 1;
        case 9: r = -b; break;
        case 10: r = a - b; set_nzcv_sub(a, b, r); return 1;
        case 11: r = a + b; set_nzcv_add(a, b, r); return 1;
        case 12: r = a | b; break; case 13: r = a * b; break;
        case 14: r = a & ~b; break; case 15: r = ~b; break;
        }
        CPU.r[rd] = r; set_nz(r); return 1;
    }
    if ((h & 0xFC00) == 0x4400) {
        int rd = (h & 7) | ((h >> 4) & 8), rm = (h >> 3) & 15, op = (h >> 8) & 3;
        uint32_t a = (rd == 15) ? pc_val() : CPU.r[rd], b = (rm == 15) ? pc_val() : CPU.r[rm];
        if (op == 0) CPU.r[rd] = a + b;
        else if (op == 1) { uint32_t r = a - b; set_nzcv_sub(a, b, r); }
        else if (op == 2) { if (rd == 15) { CPU.cpsr = (CPU.cpsr & ~0x20u) | ((b & 1) << 5); CPU.r[15] = b & ~1u; } else CPU.r[rd] = b; }
        else { CPU.cpsr = (CPU.cpsr & ~0x20u) | ((b & 1) << 5); CPU.r[R_PC] = b & ~1u; }
        return 1;
    }
    if ((h & 0xF800) == 0x4800) { CPU.r[(h >> 8) & 7] = load32(((pc + 4) & ~3u) + (uint32_t)(h & 0xFF) * 4); return 1; }
    if ((h & 0xF200) == 0x5000 || (h & 0xF200) == 0x5200) {
        int rd = h & 7, rn = (h >> 3) & 7, rm = (h >> 6) & 7, l = (h >> 11) & 1, b = (h >> 10) & 1;
        uint32_t addr = CPU.r[rn] + CPU.r[rm];
        if (l) CPU.r[rd] = b ? load8(addr) : load32(addr);
        else if (b) store8(addr, CPU.r[rd]); else store32(addr, CPU.r[rd]);
        return 1;
    }
    if ((h & 0xE000) == 0x6000) {
        int rd = h & 7, rn = (h >> 3) & 7, imm = ((h >> 6) & 31) * ((h & 0x1000) ? 1 : 4);
        int l = (h >> 11) & 1, b = (h >> 12) & 1;
        uint32_t addr = CPU.r[rn] + (uint32_t)imm;
        if (l) CPU.r[rd] = b ? load8(addr) : load32(addr);
        else if (b) store8(addr, CPU.r[rd]); else store32(addr, CPU.r[rd]);
        return 1;
    }
    if ((h & 0xF000) == 0x8000) {
        int rd = h & 7, rn = (h >> 3) & 7, imm = ((h >> 6) & 31) * 2, l = (h >> 11) & 1;
        uint32_t addr = CPU.r[rn] + (uint32_t)imm;
        if (l) CPU.r[rd] = load16(addr); else store16(addr, CPU.r[rd]);
        return 1;
    }
    if ((h & 0xF000) == 0x9000) {
        int rd = (h >> 8) & 7, l = (h >> 11) & 1; uint32_t addr = CPU.r[R_SP] + (uint32_t)(h & 0xFF) * 4;
        if (l) CPU.r[rd] = load32(addr); else store32(addr, CPU.r[rd]);
        return 1;
    }
    if ((h & 0xF000) == 0xA000) {
        int rd = (h >> 8) & 7;
        CPU.r[rd] = ((h & 0x800) ? CPU.r[R_SP] : ((pc + 4) & ~3u)) + (uint32_t)(h & 0xFF) * 4;
        return 1;
    }
    if ((h & 0xFF00) == 0xB000) {
        uint32_t imm = (uint32_t)(h & 0x7F) * 4;
        CPU.r[R_SP] = (h & 0x80) ? CPU.r[R_SP] - imm : CPU.r[R_SP] + imm;
        return 1;
    }
    if ((h & 0xF600) == 0xB400) {
        unsigned list = h & 0xFF; int lr = (h >> 8) & 1, l = (h >> 11) & 1;
        if (!l) {
            if (lr) { CPU.r[R_SP] -= 4; store32(CPU.r[R_SP], CPU.r[R_LR]); }
            for (int i = 7; i >= 0; i--) if (list & (1u << i)) { CPU.r[R_SP] -= 4; store32(CPU.r[R_SP], CPU.r[i]); }
        } else {
            for (int i = 0; i < 8; i++) if (list & (1u << i)) { CPU.r[i] = load32(CPU.r[R_SP]); CPU.r[R_SP] += 4; }
            if (lr) { uint32_t v = load32(CPU.r[R_SP]); CPU.r[R_SP] += 4; CPU.cpsr = (CPU.cpsr & ~0x20u) | ((v & 1) << 5); CPU.r[R_PC] = v & ~1u; }
        }
        return 1;
    }
    if ((h & 0xF000) == 0xC000) {
        int rn = (h >> 8) & 7, l = (h >> 11) & 1; unsigned list = h & 0xFF;
        uint32_t a = CPU.r[rn];
        for (int i = 0; i < 8; i++) if (list & (1u << i)) {
            if (l) CPU.r[i] = load32(a); else store32(a, CPU.r[i]);
            a += 4;
        }
        CPU.r[rn] = a; return 1;
    }
    if ((h & 0xF000) == 0xD000 && ((h >> 8) & 0xF) < 14) {
        if (cond_ok((h >> 8) & 0xF)) CPU.r[R_PC] = pc + 4 + (uint32_t)(int8_t)(h & 0xFF) * 2;
        return 1;
    }
    if ((h & 0xF800) == 0xE000) { CPU.r[R_PC] = pc + 4 + (uint32_t)((int16_t)((h & 0x7FF) << 5) >> 4); return 1; }
    if ((h & 0xFF00) == 0xDF00) { tl_log_line("a32: thumb svc #%u", h & 0xFF); return 1; }
    if (++Gunk < 8) tl_log_line("a32: thumb %#x at %#x not translated", h, pc);
    if (Gunk > 32) { CPU.r[R_PC] = SENTINEL; return 0; }
    return 1;
}

/* Each host thread that runs guest code gets its own guest stack (they all used GSTACK): 1 MiB, or what the game asked
 * pthread_create for when that is more. A thread that ends hands its stack to the next one: the guest heap only ever
 * grows, and a game that starts a thread per request (Football Heroes Online, and every Java thread that calls a native
 * method) used a MiB of it for each. */
typedef struct { uint32_t base, size; } gstk;
static _Thread_local uint32_t Gstack_top;
static _Thread_local uint32_t Gstack_want;
#define NGSTK 256
static gstk Gstk_free[NGSTK];
static int nGstk_free;              /* Gtab_lk */
static pthread_key_t Gstk_key;
static pthread_once_t Gstk_once = PTHREAD_ONCE_INIT;
static void gstk_release(void *p)   /* the thread is ending: no guest code runs on it any more */
{
    gstk *s = p;
    pthread_mutex_lock(&Gtab_lk);
    if (nGstk_free < NGSTK) Gstk_free[nGstk_free++] = *s;
    pthread_mutex_unlock(&Gtab_lk);
    free(s);
}
static void gstk_key_make(void) { pthread_key_create(&Gstk_key, gstk_release); }
/* The stack size the calling thread's guest code was promised (pthread_attr_setstacksize), before it first runs any. */
void tl_a32_thread_stack_size(uint32_t n) { Gstack_want = n; }
static uint32_t thread_stack(void)
{
    if (!Gstack_top) {
        uint32_t want = Gstack_want < (1u << 20) ? (1u << 20) : Gstack_want > (16u << 20) ? (16u << 20) : (Gstack_want + 0xFFFFu) & ~0xFFFFu;
        uint32_t b = 0, size = want;
        pthread_mutex_lock(&Gtab_lk);
        int best = -1;
        for (int i = 0; i < nGstk_free; i++)
            if (Gstk_free[i].size >= want && (best < 0 || Gstk_free[i].size < Gstk_free[best].size)) best = i;
        if (best >= 0) { b = Gstk_free[best].base; size = Gstk_free[best].size; Gstk_free[best] = Gstk_free[--nGstk_free]; }
        pthread_mutex_unlock(&Gtab_lk);
        if (!b) b = halloc(size);
        if (!b) return GSTACK;          /* no guest memory left: the shared one, and ask again next time */
        Gstack_top = b + size - 64u;
        pthread_once(&Gstk_once, gstk_key_make);
        gstk *s = malloc(sizeof(*s));
        if (s) { s->base = b; s->size = size; pthread_setspecific(Gstk_key, s); }
    }
    return Gstack_top;
}

static int32_t a32_call_inner(uint32_t pc, uint32_t r0, uint32_t r1, uint32_t r2, uint32_t r3)
{
    uint32_t save[16]; uint32_t cpsr = CPU.cpsr, fpscr = CPU.fpscr;
    uint64_t dsave[16];
    uint32_t sp = CPU.r[R_SP];
    memcpy(save, CPU.r, sizeof(save));
    memcpy(dsave, CPU.d, sizeof(dsave));
    memset(CPU.r, 0, sizeof(CPU.r));
    CPU.r[0] = r0; CPU.r[1] = r1; CPU.r[2] = r2; CPU.r[3] = r3;
    CPU.r[R_SP] = sp_ok(sp) ? sp : thread_stack();
    CPU.r[R_LR] = SENTINEL;
    CPU.r[R_PC] = pc & ~1u;
    CPU.cpsr = (pc & 1) ? 0x20 : 0;
    Gunk = 0;
    if (!a32dyn_run(&CPU)) {
        for (int n = 0; n < 2000000; n++) {
            if (!exec_one()) break;
            if (CPU.r[R_PC] == SENTINEL) break;
        }
    }
    int32_t r = tl_a32_quitting() ? 0 : (int32_t)CPU.r[0];
    Glast_r1 = CPU.r[1];
    memcpy(CPU.r, save, sizeof(save)); CPU.cpsr = cpsr;
    memcpy(CPU.d, dsave, sizeof(dsave)); CPU.fpscr = fpscr;
    return r;
}

void a32x_release_held(void);
int32_t tl_a32_call(uint32_t pc, uint32_t r0, uint32_t r1, uint32_t r2, uint32_t r3)
{
    if (tl_a32_quitting()) return 0;
    atomic_fetch_add(&Gin_guest, 1);
    a32_trail *T = trail_me();
    if (T) T->guest++;
    int nested = Gdepth++;
    /* The interpreter has one CPU for every thread; on Dynarmic each thread has its own, so guest threads run at once. */
    bool lk = !nested && !a32dyn_ready();
    if (lk) pthread_mutex_lock(&Glk);
    int32_t r = a32_call_inner(pc, r0, r1, r2, r3);
    --Gdepth;
    if (lk) pthread_mutex_unlock(&Glk);
    if (T) T->guest--;
    if (!nested && tl_a32_quitting()) { r = 0; a32x_release_held(); }   /* this thread is out of the ended game for good */
    atomic_fetch_sub(&Gin_guest, 1);
    return r;
}

/* Ending the game in this session (Switch Without Closing Husk). Every thread in its code leaves it at its next import or
 * where the Jit stops it; waits on its conditions and semaphores are woken and long sleeps cut short; a thread leaving gives
 * back the guest mutexes it holds; its OpenSL players stop calling back. Then no thread is in guest code and every thread the
 * game started has ended, or, after ms, some have not: false, and the game stays as it is (Close Husk is the way out). The
 * flag stays set until tl_a32_reset, so nothing (a Java thread of the old app) enters the old code in between. */
int a32x_threads_alive(void);
void a32x_quit_wake(void);
bool tl_a32_end_game(int ms)
{
    if (!Gused) return true;
    atomic_store(&Gquit, 1);
    a32dyn_set_quit(true);
    int waited = 0, in = 0, alive = 0;
    for (;;) {
        a32x_quit_wake();
        a32dyn_halt_all();
        in = atomic_load(&Gin_guest);
        alive = a32x_threads_alive();
        if (!in && !alive) break;
        if (waited >= ms) break;
        usleep(20000);
        waited += 20;
    }
    if (!in && !alive) {
        tl_log_line("a32: the game's code has stopped on every thread (%d ms)", waited);
        return true;
    }
    tl_log_line("a32: after %d ms, %d call(s) into the game's code are still under way and %d of its threads have not ended:", waited, in, alive);
    for (int t = 0; t < nGtrails && t < 64; t++) {
        a32_trail *T = Gtrails[t];
        if (!T || !T->guest) continue;
        unsigned n = __atomic_load_n(&T->n, __ATOMIC_ACQUIRE);
        tl_log_line("a32:  thread %d: %s; last imports:", t, T->inside ? "blocked inside an import" : "in guest code");
        stall_trail_print(t, n);
    }
    return false;
}

static void *a32_thread(void *p)
{
    a32_tramp *t = p;
    tl_a32_call(t->pc, t->arg, 0, 0, 0);
    free(t);
    return NULL;
}

int32_t tl_a32_jni_onload(tl_lib *L)
{
    void *p = tl_a32_sym(L, "JNI_OnLoad");
    if (!p) return 0;
    return tl_a32_call(tl_a32_va(p), JNI_VM, 0, 0, 0);
}

bool tl_a32_init(tl_lib *L)
{
    /* The interpreter cannot run a game's static constructors (Thumb-2 C++ it does not fully decode;
     * that left Minecraft on "loading the engine" for minutes). Dynarmic can, and C++ games need them. */
    struct a32_mapped *m = meta(L);
    if (!m || !a32dyn_ready()) return true;
    int n = 0;
    if (m->init) { tl_a32_call(m->init, 0, 0, 0, 0); n++; }
    for (uint32_t o = 0; o + 4 <= m->init_arraysz; o += 4) {
        uint32_t f = load32(m->init_array + o);
        if (f && f != 0xFFFFFFFFu) { tl_a32_call(f, 0, 0, 0, 0); n++; }
    }
    tl_log_line("a32: ran %d static constructor%s", n, n == 1 ? "" : "s");
    return true;
}

bool tl_dvm_class_live(const dvm_class *c);   /* husk-tl-dvm.c */
bool tl_a32_jni_native(void *fn, dvm_method *m, jobj *self, const jvalue *params, jvalue *ret)
{
    /* a Java thread of a game that has ended (nothing stops them) calling one of its natives: that code is gone */
    if (tl_a32_quitting() || !tl_dvm_class_live(m->cls)) {
        static atomic_int said;
        if (!tl_a32_quitting() && atomic_fetch_add(&said, 1) < 4)
            tl_log_line("a32: %s: a native of a game that has ended, called from one of its Java threads: not run", m->name);
        ret->j = 0;
        return true;
    }
    uint32_t pc = tl_a32_va(fn);
    uint32_t r0 = JNI_ENV;
    uint32_t r1 = (m->flags & 8) ? to_h(m->cls->jc->mirror) : to_h(self);
    uint32_t extra[96]; int ne = 0;
    int ng = 2; /* env, this/class already in r0 r1 */
    uint32_t rs[4] = { r0, r1, 0, 0 };
    for (int i = 0; i < m->nparams && ne < 94; i++) {
        char k = m->shorty[1 + i];
        uint32_t lo, hi = 0; int wide = 0;
        if (k == 'J' || k == 'D') { wide = 1; lo = (uint32_t)params[i].j; hi = (uint32_t)((uint64_t)params[i].j >> 32); }
        else if (k == 'L' || k == '[') lo = to_h(params[i].l);
        else if (k == 'Z') lo = params[i].z;
        else if (k == 'B') lo = (uint32_t)(int32_t)params[i].b;
        else if (k == 'C') lo = params[i].c;
        else if (k == 'S') lo = (uint32_t)(int32_t)params[i].s;
        else lo = (uint32_t)params[i].i;   /* I, and F as its bits (soft-float) */
        if (wide) {
            /* AAPCS: a 64-bit value takes an even register pair (r2:r3), else an 8-aligned stack slot */
            if (ng & 1) ng++;
            if (ng < 4) { rs[ng++] = lo; rs[ng++] = hi; }
            else { ng = 4; if (ne & 1) extra[ne++] = 0; extra[ne++] = lo; extra[ne++] = hi; }
        } else if (ng < 4) rs[ng++] = lo;
        else extra[ne++] = lo;
    }
    /* arguments past r3 go on this thread's guest stack, where the callee's sp will be */
    uint32_t save_sp = CPU.r[R_SP];
    uint32_t base = sp_ok(save_sp) ? save_sp : thread_stack();
    uint32_t sp = (base - 64u - (uint32_t)ne * 4u) & ~7u;
    for (int i = 0; i < ne; i++) store32(sp + (uint32_t)i * 4u, extra[i]);
    CPU.r[R_SP] = sp;
    size_t mark = t_nloc;
    int32_t r = tl_a32_call(pc, rs[0], rs[1], rs[2], rs[3]);
    CPU.r[R_SP] = save_sp;
    char rk = m->shorty[0];
    if (rk == 'L' || rk == '[') ret->l = from_h((uint32_t)r);
    else if (rk == 'Z') { ret->j = 0; ret->z = (uint8_t)r; }
    else if (rk == 'J' || rk == 'D') ret->j = (int64_t)(((uint64_t)Glast_r1 << 32) | (uint32_t)r);
    else if (rk == 'B') ret->i = (int8_t)r;
    else if (rk == 'C') ret->i = (uint16_t)r;
    else if (rk == 'S') ret->i = (int16_t)r;
    else ret->i = r;
    locals_pop(mark);
    return !tl_jni_pending();
}

