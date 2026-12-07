/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * A garbage collector for the Java world (husk-tl-gc.c), built only when HUSK_GC is 1.
 *
 * Without it nothing Java makes is ever freed while the interpreter runs: a game that allocates every frame grows until iOS
 * ends it. With it, the memory of Java objects comes from the Boehm-Demers-Weiser collector (src/bdwgc), which finds what is
 * still in use by scanning, conservatively, the places a reference can be:
 *
 *   - the stacks and registers of every thread that touches Java (husk_gc_thread registers one; all the calls below do),
 *   - Husk's own static data (the handle tables of the 32-bit layer, the engines' state),
 *   - every block the interpreter's and the JNI layer's files get from malloc: those files include husk-tl-gc-redirect.h,
 *     which sends their malloc family to the collector's heap as memory that is scanned but never collected (class tables,
 *     statics, interned strings, message queues, native peers),
 *   - what native code holds by JNI global reference, or has borrowed (an array's elements): husk_gc_pin,
 *   - two per-thread values (the pending exception, the current Thread): husk_gc_thread_slot.
 *
 * The system's free, realloc and malloc_size also take a block of the collector's heap (it is a zone of the system's malloc),
 * so memory from a file that includes the redirect may be freed by one that does not.
 *
 * Only memory an object owns is collected: the object, its fields, an array's or a string's contents, its monitor
 * (husk_gc_obj). Nothing moves, so native code's pointers stay good.
 *
 * Anything that keeps the only reference to an object somewhere else (memory from the system's malloc in a file that does not
 * include the redirect, Objective-C objects, a queued block, guest memory) must pin it.
 *
 * With HUSK_GC 0 every name here is the plain C library call it replaces, or nothing.
 */
#ifndef HUSK_TL_GC_H
#define HUSK_TL_GC_H

#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#ifndef HUSK_GC
#define HUSK_GC 0
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* The per-thread values the collector must see (thread-local variables are not scanned). */
enum { HUSK_GC_SLOT_PENDING = 0, HUSK_GC_SLOT_THREAD = 1, HUSK_GC_SLOTS = 3 };

#if HUSK_GC

/* Make the calling thread known to the collector (its stack is scanned, and it is paused during a collection). Cheap when
 * already done; undone by itself when the thread ends. */
void husk_gc_thread(void);
/* One of the thread's own slots, for a reference only this thread holds. */
void **husk_gc_thread_slot(int i);
/* The calling thread has just set (or dropped) its stack for signal handlers: the collector scans that one too. */
void husk_gc_altstack(void);

/* Zeroed memory an object owns. `pointers`: it may hold references (an object, its fields, an object array); false for a
 * string's or a primitive array's contents, which are never scanned. Collected once nothing refers to it, from the time the
 * Java runtime is up; before that (objects counted by reference) it lives until freed. */
void *husk_gc_obj(size_t n, bool pointers);
/* The same block, larger (or a new one when p is NULL). The added part of one with pointers is zeroed. */
void *husk_gc_obj_resize(void *p, size_t n, bool pointers);

/* Keep an object alive until it is unpinned as many times. */
void husk_gc_pin(void *p);
void husk_gc_unpin(void *p);

/* The Java runtime is up: objects made from here on are collected. */
void husk_gc_runtime_up(void);
/* A 32-bit game is loaded (its native code holds Java objects only through Husk's handle tables), or gone. Collections run
 * only while one is and the runtime is up: 64-bit engines keep local references in memory the collector does not scan. */
void husk_gc_guest32(bool on);

/* One line for the memory heartbeat. */
void husk_gc_stats(char *out, size_t n);

/* What husk-tl-gc-redirect.h turns the malloc family into: scanned, never collected, freed by free as before. free and
 * realloc take memory from the system's malloc too. */
void *husk_gc_malloc(size_t n);
void *husk_gc_calloc(size_t count, size_t size);
void *husk_gc_realloc(void *p, size_t n);
void husk_gc_free(void *p);
char *husk_gc_strdup(const char *s);
char *husk_gc_strndup(const char *s, size_t n);

/* The system's malloc, by a name the redirect leaves alone: for large blocks that hold no references (a DEX's bytes, pixels),
 * which need not be scanned. Freed by free, redirected or not. */
void *husk_raw_malloc(size_t n);
void *husk_raw_calloc(size_t count, size_t size);
void *husk_raw_realloc(void *p, size_t n);

#else

#define husk_gc_thread() ((void)0)
#define husk_gc_altstack() ((void)0)
#define husk_gc_obj(n, pointers) calloc(1, (n))
#define husk_gc_obj_resize(p, n, pointers) realloc((p), (n))
#define husk_gc_pin(p) ((void)(p))
#define husk_gc_unpin(p) ((void)(p))
#define husk_gc_runtime_up() ((void)0)
#define husk_gc_guest32(on) ((void)(on))
#define husk_gc_stats(out, n) ((void)((out)[0] = 0))
#define husk_raw_malloc(n) malloc(n)
#define husk_raw_calloc(count, size) calloc((count), (size))
#define husk_raw_realloc(p, n) realloc((p), (n))

#endif

#ifdef __cplusplus
}
#endif

#endif
