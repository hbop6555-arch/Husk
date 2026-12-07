/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * Included LAST by each file of the Java world whose own structures can hold references to Java objects (class tables, statics,
 * queues, native peers): with the collector built in (HUSK_GC), the file's malloc family comes from the collector's heap, as
 * memory that is scanned for references and never collected -- so what those structures point at stays alive, and they are
 * freed by free exactly as before. See husk-tl-gc.h.
 *
 * Object-like macros, so that `free` passed as a function pointer is redirected too. Every system header the file needs must
 * come before this one.
 */
#ifndef HUSK_TL_GC_REDIRECT_H
#define HUSK_TL_GC_REDIRECT_H

#include "husk-tl-gc.h"

#if HUSK_GC
#undef malloc
#undef calloc
#undef realloc
#undef free
#undef strdup
#undef strndup
#define malloc husk_gc_malloc
#define calloc husk_gc_calloc
#define realloc husk_gc_realloc
#define free husk_gc_free
#define strdup husk_gc_strdup
#define strndup husk_gc_strndup
#endif

#endif
