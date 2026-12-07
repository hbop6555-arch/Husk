# The Boehm-Demers-Weiser collector, as bundled with Husk

This directory is a trimmed copy of **bdwgc 8.2.12** (https://github.com/ivmai/bdwgc, release `v8.2.12`,
`gc-8.2.12.tar.gz`, sha256 `42e5194ad06ab6ffb806c83eb99c03462b495d979cda782f3c72c08af833cd4e`). Its licence (MIT-style)
is in `README.QUICK`; its authors are in `AUTHORS`.

It is used only by a build made with `HUSK_GC=1` (the `gc` input of `.github/workflows/build-pinned.yml`). Husk's side is
`src/translation-layer-next/husk-tl-gc.h` (what is collected, what is scanned), `husk-tl-gc.c` and `husk-tl-gc-bdw.c`
(the compile-time settings, and the one translation unit that compiles the collector).

## What was kept

- The top-level `.c` files that `extra/gc.c` includes, and `extra/gc.c` itself: the collector is compiled as that single
  file. Nothing here is listed in the Xcode project.
- `include/` (the public headers) and `include/private/`.
- `README.md`, `README.QUICK`, `AUTHORS`.

Left out: the build systems, tests, documentation, C++ interface, `cord`, `tools`, and `libatomic_ops` (the compiler's
atomics are used: `GC_BUILTIN_ATOMIC`).

## What was changed

Every file is byte-for-byte the release's, except `darwin_stop_world.c`, which has three additions, each under its own
macro (all three are defined by `husk-tl-gc-bdw.c`):

- `HUSK_GC_PUSH_NEON`: a stopped thread's 32 vector registers are scanned as well as its general ones. Compilers keep
  pointers there while copying structures, and stock bdwgc does not look.
- `HUSK_GC_DEAD_THREADS`: a registered thread that turns out to be gone when the world is stopped (`thread_suspend` says
  the port is dead) is dropped with a warning. Stock bdwgc aborts the process.
- `HUSK_GC_STACK_BOUNDS`: a stopped thread whose stack pointer is on neither its own stack nor its registered signal
  stack has its own stack scanned whole. Stock bdwgc scans from that pointer to the top of the thread's stack, which
  can run through unmapped memory.

## Updating

Replace the files with those of the new release, re-apply the three blocks in `darwin_stop_world.c` (search for
`HUSK_GC_`), and check `husk-tl-gc-bdw.c`'s list of settings against the release's `README.macros`.
