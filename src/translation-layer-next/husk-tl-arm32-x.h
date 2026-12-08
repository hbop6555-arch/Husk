/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * The 32-bit layer's library: the libc, libm, zlib, GLES, socket and pthread functions an armeabi game imports,
 * each reading its arguments the way 32-bit ARM code passes them (AAPCS, soft-float: a float in a core register,
 * a double in an even pair, the rest on the guest stack). husk-tl-arm32.c binds imports to these by name.
 */
#ifndef HUSK_TL_ARM32_X_H
#define HUSK_TL_ARM32_X_H

#include <stdbool.h>
#include <stdint.h>

#include "husk-tl-arm32-dyn.h"

#ifdef __cplusplus
extern "C" {
#endif

/* An import: the thread's registers (r0-r3 arguments, sp for the rest), the result left in r0 (and r1).
 * Setting r[15] to the return sentinel ends the guest call (abort, exit). data is what a32x_find returned. */
typedef void (*a32x_fn)(a32dyn_cpu *c, void *data);

/* The import called name, or NULL when there is none. */
a32x_fn a32x_find(const char *name, void **data);
/* A data import (stdio's __sF, the ctype tables, the stack guard, OpenSL's interface IDs): its guest address, or 0. */
uint32_t a32x_data(const char *name);
/* The guest's malloc, with a free and a realloc that work. */
uint32_t a32x_malloc(uint32_t n);
void a32x_free(uint32_t p);

/* Arguments past the fixed ones: a variadic call's (registers from first_reg, then the stack) or a va_list's. */
typedef struct { const a32dyn_cpu *c; int ncrn; uint32_t mem; bool va; } a32x_args;
void a32x_args_regs(a32x_args *a, const a32dyn_cpu *c, int first_reg);
void a32x_args_va(a32x_args *a, uint32_t ap);
uint32_t a32x_arg32(a32x_args *a);
uint64_t a32x_arg64(a32x_args *a);          /* a long long or a double: 8-aligned */

/* What the game allocates through the bridge, summed and logged every 10 seconds (to find what a slow leak is made of). */
enum { A32X_JSTRING, A32X_JARRAY, A32X_TEXUPLOAD, A32X_TEXGEN, A32X_TEXDEL, A32X_BUFDATA, A32X_GLERR, A32X_NSTATS };
void a32x_note(int what, uint64_t bytes);

/* From husk-tl-arm32.c */
uint32_t tl_a32_lookup(const char *name);   /* an export of a mapped library, or 0 */
uint32_t tl_a32_sentinel(void);              /* the address a guest call returns to when it is done */
uint32_t tl_a32_import(const char *name);    /* the guest address that calls the import called name (an svc slot) */
int32_t tl_a32_call(uint32_t pc, uint32_t r0, uint32_t r1, uint32_t r2, uint32_t r3);

#ifdef __cplusplus
}
#endif

#endif /* HUSK_TL_ARM32_X_H */
