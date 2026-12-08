/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * The 32-bit translation layer's CPU on Dynarmic, an ARM32 JIT (A32, Thumb-2, VFP, NEON).
 * husk-tl-arm32.c keeps the loader, the import table and the JNI bridge; this runs the code.
 */
#ifndef HUSK_TL_ARM32_DYN_H
#define HUSK_TL_ARM32_DYN_H

#include <stdbool.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* The register file husk-tl-arm32.c keeps per thread (its a32_cpu). */
typedef struct {
    uint32_t r[16];
    uint32_t cpsr;          /* NZCV in 31..28, T in bit 5 */
    uint32_t fpscr;
    uint64_t d[16];
} a32dyn_cpu;

/* An svc the guest executed: an import slot, the return sentinel, or a real system call.
 * Runs with the thread's register file (the one passed to a32dyn_run) up to date, and may change
 * r0-r14 in it. Returns true when the call should end (the sentinel, or abort()). */
typedef bool (*a32dyn_svc_fn)(uint32_t swi);

/* Guest memory is [mem, mem + size), flat. Safe to call more than once. */
void a32dyn_init(uint8_t *mem, uint32_t size, a32dyn_svc_fn svc);

/* More guest memory, a block of its own: [mem, mem + size) is guest [va, va + size). After a32dyn_init. */
void a32dyn_extend(uint8_t *mem, uint32_t va, uint32_t size);

/* Whether Dynarmic can run code here (it has guest memory and JIT memory). */
bool a32dyn_ready(void);

/* Run from cpu->r[15] (Thumb when cpsr bit 5 is set) until the svc hook says to stop.
 * cpu is updated with the final registers. Returns false when Dynarmic could not run the call
 * at all (no JIT memory), and the caller should use the interpreter. */
bool a32dyn_run(a32dyn_cpu *cpu);

/* The guest space now holds another game: every Jit drops what it compiled before it runs again. */
void a32dyn_new_session(void);

/* Ending a game: while on, a run that is asked to stop (a32dyn_halt_all, every Jit) ends where it is. */
void a32dyn_set_quit(bool on);
void a32dyn_halt_all(void);

#ifdef __cplusplus
}
#endif

#endif /* HUSK_TL_ARM32_DYN_H */
