/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * Husk's side of the garbage collector for the Java world: see husk-tl-gc.h for what is collected and what is scanned. The
 * collector itself is the Boehm-Demers-Weiser one, compiled by husk-tl-gc-bdw.c from src/bdwgc.
 *
 * How it is set up here:
 *   - Started before main(), on the main thread, which the collector then treats as the thread that never ends.
 *   - It is told nothing about loaded libraries (on iOS their data cannot hold a Java object): the only static data scanned is
 *     this executable's own __DATA, added by hand.
 *   - Threads are registered one by one, the first time each touches Java, and unregistered by a pthread key's destructor.
 *     Threads that never do (the audio output, the freeze watcher, the JIT's helpers) are not paused by a collection.
 *   - Collections run only while a 32-bit game is loaded and the Java runtime is up; until then the heap only grows, which is
 *     what Husk did before. A file named husk-gc-off in the app's Documents keeps them off for good (to compare on the phone).
 *   - The system's malloc is given a zone that answers for the collector's heap, so that free, realloc and malloc_size on one of
 *     its blocks work from anywhere (a file that does not include the redirect, a system framework).
 */
#define _DARWIN_C_SOURCE
#include "husk-tl-gc.h"

#if HUSK_GC

#include <dlfcn.h>
#include <malloc/malloc.h>
#include <mach-o/getsect.h>
#include <mach-o/loader.h>
#include <mach/mach_time.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <unistd.h>

#define GC_THREADS 1
#define GC_NO_THREAD_REDIRECTS 1
#include "gc.h"

void tl_log_line(const char *fmt, ...);
void tl_log_raw(const char *s, size_t n);

static pthread_once_t g_once = PTHREAD_ONCE_INIT;
static pthread_key_t g_key;
static atomic_bool g_managed;                 /* the Java runtime is up: what objects own is collected */
static atomic_bool g_guest32;                 /* a 32-bit game is loaded */
static bool g_never;                          /* husk-gc-off: no collections at all */
static bool g_collecting;                     /* collections are enabled (under g_mode_lk) */
static pthread_mutex_t g_mode_lk = PTHREAD_MUTEX_INITIALIZER;
static atomic_int g_threads;

/* a collection's pause, measured from the collector's own events (called with its lock held and other threads stopped: nothing
 * here may lock or allocate) */
static mach_timebase_info_data_t g_tb;
static _Atomic uint64_t g_stop_at, g_pause_last, g_pause_max, g_pause_all;
static _Atomic uint32_t g_runs;
static _Atomic uint32_t g_zone_frees;         /* blocks of the collector's that came back through the system's free */

/* Said without a lock and without malloc: this can run while other threads are stopped inside either. */
static void say(const char *s)
{
    size_t n = strlen(s);
    ssize_t w = write(2, s, n); (void)w;
    tl_log_raw(s, n);
}

static void GC_CALLBACK on_warn(char *msg, GC_word arg)
{
    static atomic_int said;
    if (atomic_fetch_add(&said, 1) >= 60) return;        /* a warning that repeats does so for ever */
    char b[400];
    int k = snprintf(b, sizeof(b), "gc: ");
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wformat-nonliteral"
    snprintf(b + k, sizeof(b) - (size_t)k, msg, (unsigned long)arg);       /* the collector's formats take one word */
#pragma clang diagnostic pop
    say(b);
}

static void GC_CALLBACK on_abort(const char *msg)
{
    say("gc: fatal: ");
    say(msg ? msg : "(no message)");
    say("\n");
}

static void GC_CALLBACK on_event(GC_EventType e)
{
    if (e == GC_EVENT_PRE_STOP_WORLD) atomic_store_explicit(&g_stop_at, mach_absolute_time(), memory_order_relaxed);
    else if (e == GC_EVENT_POST_START_WORLD) {
        uint64_t t0 = atomic_load_explicit(&g_stop_at, memory_order_relaxed);
        uint64_t ns = (mach_absolute_time() - t0) * g_tb.numer / (g_tb.denom ? g_tb.denom : 1);
        atomic_store_explicit(&g_pause_last, ns, memory_order_relaxed);
        atomic_fetch_add_explicit(&g_pause_all, ns, memory_order_relaxed);
        if (ns > atomic_load_explicit(&g_pause_max, memory_order_relaxed)) atomic_store_explicit(&g_pause_max, ns, memory_order_relaxed);
        atomic_fetch_add_explicit(&g_runs, 1, memory_order_relaxed);
    }
}

static void thread_leave(void *v);
static void zone_start(void);

/* This executable's own static data: where Husk's C keeps Java objects between calls (handle tables, engine state, caches), and
 * where the collector keeps its own thread table. */
static void add_static_roots(void)
{
    Dl_info di;
    if (!dladdr((const void *)&add_static_roots, &di) || !di.dli_fbase) { say("gc: fatal: this image was not found\n"); abort(); }
    const struct mach_header_64 *mh = (const struct mach_header_64 *)di.dli_fbase;
    static const char *const sect[] = { "__data", "__bss", "__common" };
    for (size_t i = 0; i < sizeof(sect) / sizeof(sect[0]); i++) {
        unsigned long n = 0;
        uint8_t *p = getsectiondata(mh, "__DATA", sect[i], &n);
        if (p && n) GC_add_roots(p, p + n);
    }
}

static void boot(void)
{
    mach_timebase_info(&g_tb);
    GC_set_no_dls(1);
    GC_set_warn_proc(on_warn);
    GC_set_abort_func(on_abort);
    GC_set_finalize_on_demand(1);
    GC_init();
    add_static_roots();
    GC_allow_register_threads();
    GC_set_on_collection_event(on_event);
    GC_disable();                                        /* until a 32-bit game runs Java: husk_gc_guest32, husk_gc_runtime_up */
    pthread_key_create(&g_key, thread_leave);
    zone_start();
    const char *home = getenv("HOME");
    char off[1100];
    if (home && snprintf(off, sizeof(off), "%s/Documents/husk-gc-off", home) < (int)sizeof(off) && access(off, F_OK) == 0) g_never = true;
}
/* Before main(), so that the collector's first thread is the main one. */
__attribute__((constructor)) static void boot_early(void) { pthread_once(&g_once, boot); }

/* A thread with a stack of its own for signal handlers (tl_thread_altstack, or a guest's sigaltstack): were it stopped inside
 * one, the collector must know that the stack pointer it finds is on that stack, and scan both. For a registered thread. */
static void altstack_note(void)
{
    stack_t ss;
    if (sigaltstack(NULL, &ss) != 0) return;
    bool on = !(ss.ss_flags & SS_DISABLE) && ss.ss_sp && ss.ss_size;
    pthread_t me = pthread_self();
    size_t sz = pthread_get_stacksize_np(me);
    GC_register_altstack((char *)pthread_get_stackaddr_np(me) - sz, sz, on ? ss.ss_sp : NULL, on ? ss.ss_size : 0);
}

static void **thread_enter(void)
{
    pthread_once(&g_once, boot);
    bool mine = false;
    if (!GC_thread_is_registered()) {
        struct GC_stack_base sb;
        if (GC_get_stack_base(&sb) != GC_SUCCESS) { say("gc: fatal: a thread's stack was not found\n"); abort(); }
        mine = GC_register_my_thread(&sb) == GC_SUCCESS;
    }
    altstack_note();
    void **b = GC_malloc_uncollectable((HUSK_GC_SLOTS + 1) * sizeof(void *));
    if (!b) { say("gc: fatal: no memory for a thread's slots\n"); abort(); }
    b[HUSK_GC_SLOTS] = mine ? (void *)(uintptr_t)1 : NULL;       /* registered here: unregistered when the thread ends */
    pthread_setspecific(g_key, b);
    atomic_fetch_add(&g_threads, 1);
    return b;
}
static void thread_leave(void *v)
{
    void **b = v;
    bool mine = b[HUSK_GC_SLOTS] != NULL;
    GC_free(b);
    if (mine) GC_unregister_my_thread();
    atomic_fetch_sub(&g_threads, 1);
}

void husk_gc_thread(void) { if (!pthread_getspecific(g_key)) thread_enter(); }
/* The calling thread's signal stack was just set or dropped. A thread the collector does not know yet is looked at when it
 * registers. */
void husk_gc_altstack(void) { if (pthread_getspecific(g_key)) altstack_note(); }
void **husk_gc_thread_slot(int i)
{
    void **b = pthread_getspecific(g_key);
    if (!b) b = thread_enter();
    return &b[i];
}

/* ---------------------------------------------------------------- what objects own */

void *husk_gc_obj(size_t n, bool pointers)
{
    husk_gc_thread();
    if (!n) n = 1;
    void *p;
    if (atomic_load_explicit(&g_managed, memory_order_relaxed)) p = pointers ? GC_malloc(n) : GC_malloc_atomic(n);
    else p = pointers ? GC_malloc_uncollectable(n) : GC_malloc_atomic_uncollectable(n);
    if (p && !pointers) memset(p, 0, n);                 /* memory with pointers comes zeroed */
    return p;
}

void *husk_gc_obj_resize(void *p, size_t n, bool pointers)
{
    if (!p) return husk_gc_obj(n, pointers);
    if (!GC_base(p)) return realloc(p, n);
    husk_gc_thread();
    if (!n) n = 1;
    size_t old = GC_size(p);
    void *q = GC_realloc(p, n);
    if (q && !pointers && n > old) memset((char *)q + old, 0, n - old);
    return q;
}

/* ---------------------------------------------------------------- pins */

/* Objects native code holds where the collector does not look: an open-addressed table of them, itself memory the collector
 * scans, with a count each. */
static pthread_mutex_t g_pin_lk = PTHREAD_MUTEX_INITIALIZER;
static void **g_pin_key;
static uint32_t *g_pin_cnt;
static size_t g_pin_cap, g_pin_used, g_pin_live;         /* used: slots that are not empty (live ones and tombstones) */
#define PIN_TOMB ((void *)(uintptr_t)1)

static size_t pin_hash(const void *p, size_t cap) { return (size_t)((((uintptr_t)p >> 4) * 0x9E3779B97F4A7C15ull) >> 20) & (cap - 1); }

static bool pin_grow(void)
{
    size_t cap = 256;
    while (cap < g_pin_live * 4) cap *= 2;
    void **key = GC_malloc_uncollectable(cap * sizeof(void *));
    uint32_t *cnt = GC_malloc_atomic_uncollectable(cap * sizeof(uint32_t));
    if (!key || !cnt) { if (key) GC_free(key); if (cnt) GC_free(cnt); return false; }
    memset(cnt, 0, cap * sizeof(uint32_t));
    for (size_t i = 0; i < g_pin_cap; i++) {
        void *k = g_pin_key[i];
        if (!k || k == PIN_TOMB) continue;
        size_t j = pin_hash(k, cap);
        while (key[j]) j = (j + 1) & (cap - 1);
        key[j] = k; cnt[j] = g_pin_cnt[i];
    }
    void **okey = g_pin_key; uint32_t *ocnt = g_pin_cnt;
    g_pin_key = key; g_pin_cnt = cnt; g_pin_cap = cap; g_pin_used = g_pin_live;
    if (okey) GC_free(okey);
    if (ocnt) GC_free(ocnt);
    return true;
}

void husk_gc_pin(void *p)
{
    if (!p) return;
    husk_gc_thread();
    pthread_mutex_lock(&g_pin_lk);
    if ((g_pin_used + 1) * 4 > g_pin_cap * 3 && !pin_grow() && g_pin_used + 1 >= g_pin_cap) {
        pthread_mutex_unlock(&g_pin_lk);
        say("gc: no memory for the table of pinned objects\n");
        return;
    }
    size_t j = pin_hash(p, g_pin_cap), tomb = SIZE_MAX;
    for (;;) {
        void *k = g_pin_key[j];
        if (k == p) { g_pin_cnt[j]++; break; }
        if (k == PIN_TOMB) { if (tomb == SIZE_MAX) tomb = j; }
        else if (!k) {
            if (tomb != SIZE_MAX) j = tomb; else g_pin_used++;
            g_pin_key[j] = p; g_pin_cnt[j] = 1; g_pin_live++;
            break;
        }
        j = (j + 1) & (g_pin_cap - 1);
    }
    pthread_mutex_unlock(&g_pin_lk);
}

void husk_gc_unpin(void *p)
{
    if (!p) return;
    pthread_mutex_lock(&g_pin_lk);
    if (g_pin_cap) {
        size_t j = pin_hash(p, g_pin_cap);
        for (size_t n = 0; n < g_pin_cap; n++, j = (j + 1) & (g_pin_cap - 1)) {
            void *k = g_pin_key[j];
            if (!k) break;
            if (k != p) continue;
            if (--g_pin_cnt[j] == 0) { g_pin_key[j] = PIN_TOMB; g_pin_live--; }
            break;
        }
    }
    pthread_mutex_unlock(&g_pin_lk);
}

/* ---------------------------------------------------------------- when collections run */

static void mode_update(void)
{
    pthread_once(&g_once, boot);
    pthread_mutex_lock(&g_mode_lk);
    bool want = !g_never && atomic_load(&g_managed) && atomic_load(&g_guest32);
    bool changed = want != g_collecting;
    if (want && !g_collecting) GC_enable();
    else if (!want && g_collecting) GC_disable();
    g_collecting = want;
    pthread_mutex_unlock(&g_mode_lk);
    if (changed) tl_log_line("gc: collections %s (heap %zu MiB)", want ? "on: a 32-bit game is running Java" : "off", GC_get_heap_size() >> 20);
}

void husk_gc_runtime_up(void)
{
    if (atomic_exchange(&g_managed, true)) return;
    tl_log_line("gc: the Java heap is collected from here on (bdwgc %d.%d.%d)%s", GC_VERSION_MAJOR, GC_VERSION_MINOR, GC_VERSION_MICRO,
                g_never ? "; husk-gc-off is present: no collections" : "");
    mode_update();
}

void husk_gc_guest32(bool on)
{
    if (atomic_exchange(&g_guest32, on) == on) return;
    mode_update();
}

void husk_gc_stats(char *out, size_t n)
{
    if (!n) return;
    out[0] = 0;
    if (!atomic_load(&g_managed)) return;
    uint32_t runs = atomic_load(&g_runs);
    int k = snprintf(out, n, "gc: heap %zu MiB (%zu free, %zu given back), +%zu KiB since the last of %u collections; pauses: last %llu ms, longest %llu ms, all %llu ms; %d threads, %zu pinned%s",
             GC_get_heap_size() >> 20, GC_get_free_bytes() >> 20, GC_get_unmapped_bytes() >> 20, GC_get_bytes_since_gc() >> 10, runs,
             (unsigned long long)(atomic_load(&g_pause_last) / 1000000), (unsigned long long)(atomic_load(&g_pause_max) / 1000000),
             (unsigned long long)(atomic_load(&g_pause_all) / 1000000), atomic_load(&g_threads), g_pin_live,
             g_collecting ? "" : "; collections off");
    uint32_t zf = atomic_load(&g_zone_frees);
    if (zf && k > 0 && (size_t)k < n) snprintf(out + k, n - (size_t)k, "; %u freed through the system's free", zf);
}

/* ---------------------------------------------------------------- the redirected malloc family */

void *husk_gc_malloc(size_t n)
{
    husk_gc_thread();
    return GC_malloc_uncollectable(n ? n : 1);
}

void *husk_gc_calloc(size_t count, size_t size)
{
    if (size && count > SIZE_MAX / size) return NULL;
    husk_gc_thread();
    size_t n = count * size;
    return GC_malloc_uncollectable(n ? n : 1);           /* zeroed */
}

void *husk_gc_realloc(void *p, size_t n)
{
    if (!p) return husk_gc_malloc(n);
    if (!GC_base(p)) return realloc(p, n);               /* the system's: it stays the system's */
    husk_gc_thread();
    return GC_realloc(p, n ? n : 1);
}

void husk_gc_free(void *p)
{
    if (!p) return;
    void *b = GC_base(p);
    if (b) GC_free(b); else free(p);
}

char *husk_gc_strdup(const char *s)
{
    size_t n = strlen(s) + 1;
    husk_gc_thread();
    char *d = GC_malloc_atomic_uncollectable(n);
    if (d) memcpy(d, s, n);
    return d;
}

char *husk_gc_strndup(const char *s, size_t n)
{
    size_t l = strnlen(s, n);
    husk_gc_thread();
    char *d = GC_malloc_atomic_uncollectable(l + 1);
    if (d) { memcpy(d, s, l); d[l] = 0; }
    return d;
}

/* ---------------------------------------------------------------- the collector's heap, as a zone of the system's malloc */

/* The system's free, realloc and malloc_size ask each of malloc's zones whose a pointer is: its own first, so this one is asked
 * only about a pointer that is not theirs, and says yes for the start of a block in the collector's heap. Such a block freed
 * by code that does not include the redirect is then freed here, where it would have aborted the app ("pointer being freed was
 * not allocated"). Nothing is given out by this zone on its own. Its size function runs without a lock, on any thread. */
static size_t zn_size(malloc_zone_t *z, const void *p)
{
    (void)z;
    void *q = (void *)(uintptr_t)p;
    return q && GC_base(q) == q ? GC_size(q) : 0;
}
static void *zn_malloc(malloc_zone_t *z, size_t n) { (void)z; return husk_gc_malloc(n); }
static void *zn_calloc(malloc_zone_t *z, size_t count, size_t size) { (void)z; return husk_gc_calloc(count, size); }
static void *zn_valloc(malloc_zone_t *z, size_t n) { (void)z; (void)n; return NULL; }
static void zn_free(malloc_zone_t *z, void *p)
{
    (void)z;
    if (!p) return;
    atomic_fetch_add_explicit(&g_zone_frees, 1, memory_order_relaxed);
    GC_free(p);
}
static void *zn_realloc(malloc_zone_t *z, void *p, size_t n) { (void)z; return husk_gc_realloc(p, n); }
static void zn_destroy(malloc_zone_t *z) { (void)z; }
static unsigned zn_batch_malloc(malloc_zone_t *z, size_t n, void **out, unsigned count) { (void)z; (void)n; (void)out; (void)count; return 0; }
static void zn_batch_free(malloc_zone_t *z, void **v, unsigned count) { for (unsigned i = 0; i < count; i++) zn_free(z, v[i]); }

static kern_return_t zi_enumerate(task_t task, void *ctx, unsigned mask, vm_address_t zone, memory_reader_t reader, vm_range_recorder_t recorder)
{
    (void)task; (void)ctx; (void)mask; (void)zone; (void)reader; (void)recorder;
    return KERN_SUCCESS;                                 /* nothing listed: the heap is the collector's to describe */
}
static size_t zi_good_size(malloc_zone_t *z, size_t n) { (void)z; return n; }
static boolean_t zi_check(malloc_zone_t *z) { (void)z; return 1; }
static void zi_print(malloc_zone_t *z, boolean_t verbose) { (void)z; (void)verbose; }
static void zi_log(malloc_zone_t *z, void *addr) { (void)z; (void)addr; }
static void zi_lock(malloc_zone_t *z) { (void)z; }
static void zi_unlock(malloc_zone_t *z) { (void)z; }
static boolean_t zi_locked(malloc_zone_t *z) { (void)z; return 0; }
/* What the heartbeat's "malloc in use" adds up: the part of the collector's heap that is not free. Lock-free. */
static void zi_statistics(malloc_zone_t *z, malloc_statistics_t *s)
{
    (void)z;
    size_t heap = GC_get_heap_size(), fr = GC_get_free_bytes();
    s->blocks_in_use = 0;
    s->size_in_use = heap > fr ? heap - fr : 0;
    s->max_size_in_use = heap;
    s->size_allocated = heap;
}

static malloc_zone_t g_zone;
static malloc_introspection_t g_zone_intro;

static void zone_start(void)
{
    g_zone_intro.enumerator = zi_enumerate;
    g_zone_intro.good_size = zi_good_size;
    g_zone_intro.check = zi_check;
    g_zone_intro.print = zi_print;
    g_zone_intro.log = zi_log;
    g_zone_intro.force_lock = zi_lock;
    g_zone_intro.force_unlock = zi_unlock;
    g_zone_intro.statistics = zi_statistics;
    g_zone_intro.zone_locked = zi_locked;
    g_zone.size = zn_size;
    g_zone.malloc = zn_malloc;
    g_zone.calloc = zn_calloc;
    g_zone.valloc = zn_valloc;
    g_zone.free = zn_free;
    g_zone.realloc = zn_realloc;
    g_zone.destroy = zn_destroy;
    g_zone.zone_name = "HuskJavaHeap";
    g_zone.batch_malloc = zn_batch_malloc;
    g_zone.batch_free = zn_batch_free;
    g_zone.introspect = &g_zone_intro;
    g_zone.version = 8;                                  /* memalign, free_definite_size, pressure_relief: none (NULL is allowed) */
    malloc_zone_register(&g_zone);
}

void *husk_raw_malloc(size_t n) { return malloc(n); }
void *husk_raw_calloc(size_t count, size_t size) { return calloc(count, size); }
void *husk_raw_realloc(void *p, size_t n) { return realloc(p, n); }

#else

typedef int husk_gc_not_built;

#endif
