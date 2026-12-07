/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * The Boehm-Demers-Weiser collector (src/bdwgc: version 8.2.12, its own license in README.QUICK there), compiled as one object
 * with the settings Husk needs. Nothing of Husk's is here: husk-tl-gc.c is the side that uses it. Needs src/bdwgc/include on
 * the header search path (project.yml).
 *
 *   GC_THREADS, GC_NO_THREAD_REDIRECTS   threads, registered by hand: pthread_create is not replaced
 *   GC_NO_THREADS_DISCOVERY              never asks the kernel for every thread of the task: only registered ones are paused
 *   ALL_INTERIOR_POINTERS                a pointer into the middle of a block keeps it (array contents, field slots)
 *   GC_ATOMIC_UNCOLLECTABLE              memory that is neither scanned nor collected (C strings of the tables)
 *   LARGE_CONFIG                         tables and heap increments sized for a heap of gigabytes (under a 64-bit engine the
 *                                        Java heap is never collected and only grows)
 *   USE_MMAP, USE_MUNMAP                 the heap is mapped, and what stays free goes back to the system
 *   NO_EXECUTE_PERMISSION                the heap is not executable (iOS refuses such a mapping)
 *   GC_DISABLE_INCREMENTAL               no page-protection tricks: a collection stops the registered threads, marks, restarts them
 *   USE_PTHREAD_LOCKS                    a mutex for the allocation lock, not a spin lock (threads here differ in priority)
 *   GC_BUILTIN_ATOMIC                    the compiler's atomics (libatomic_ops is not bundled)
 *   NO_HANDLE_FORK, NO_GETENV, NO_DEBUGGING, NO_DYLD_BIND_FULLY_IMAGE   nothing an iOS app uses
 *   HUSK_GC_PUSH_NEON, HUSK_GC_DEAD_THREADS, HUSK_GC_STACK_BOUNDS   Husk's three changes in darwin_stop_world.c (see
 *                                        src/bdwgc/HUSK.md)
 */
#include "husk-tl-gc.h"

#if HUSK_GC

#define GC_THREADS 1
#define GC_NO_THREAD_REDIRECTS 1
#define GC_NO_THREADS_DISCOVERY 1
#define ALL_INTERIOR_POINTERS 1
#define GC_ATOMIC_UNCOLLECTABLE 1
#define LARGE_CONFIG 1
#define USE_MMAP 1
#define USE_MUNMAP 1
#define NO_EXECUTE_PERMISSION 1
#define GC_DISABLE_INCREMENTAL 1
#define USE_PTHREAD_LOCKS 1
#define GC_BUILTIN_ATOMIC 1
#define NO_HANDLE_FORK 1
#define NO_GETENV 1
#define NO_DEBUGGING 1
#define NO_DYLD_BIND_FULLY_IMAGE 1
#define HUSK_GC_PUSH_NEON 1
#define HUSK_GC_DEAD_THREADS 1
#define HUSK_GC_STACK_BOUNDS 1

#if defined(__clang__)
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
#pragma clang diagnostic ignored "-Wunused-function"
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wsign-compare"
#pragma clang diagnostic ignored "-Wshorten-64-to-32"
#pragma clang diagnostic ignored "-Wconversion"
#pragma clang diagnostic ignored "-Wcomma"
#pragma clang diagnostic ignored "-Wstrict-prototypes"
#pragma clang diagnostic ignored "-Wimplicit-fallthrough"
#pragma clang diagnostic ignored "-Wformat-nonliteral"
#endif

#include "../bdwgc/extra/gc.c"

#else

typedef int husk_gc_bdw_not_built;

#endif
