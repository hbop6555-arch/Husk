#!/bin/bash
# Dynarmic (azahar-emu/dynarmic, 0BSD): an ARM32 JIT (A32, Thumb-2, VFP, NEON) for the translation
# layer's 32-bit games (src/translation-layer-next/husk-tl-arm32-dyn.cpp). Built static for iOS arm64.
#
# Four changes so it fits Husk, applied here:
#   - oaknut's CodeBlock takes its memory from Husk's JIT region (HUSK_XMEM): two views of the same
#     pages, written through one and run from the other, which is the only executable memory there is
#     on the phone. Dynarmic's code generators are told both views.
#   - no mach exception handler on iOS (fastmem is not used; the page table is).
#   - merryhime's repositories are gone: oaknut comes from azahar-emu's copy.
#   - a full code cache is not emptied in the middle of a run: Husk is asked (husk_dynarmic_cache_full).
#
# Output: build/ios-arm64/lib/{libdynarmic,libmcl,libfmt}.a, headers in build/ios-arm64/include/dynarmic-src.
set -euo pipefail
R="$(cd "$(dirname "$0")/.." && pwd)"
SRC="$R/third_party/dynarmic"
B="$R/third_party/build/dynarmic-ios"
OUT="$R/build/ios-arm64"

if [ ! -d "$SRC/.git" ]; then
    rm -rf "$SRC"
    git clone https://github.com/azahar-emu/dynarmic.git "$SRC"
    git -C "$SRC" submodule init
    git -C "$SRC" config submodule.oaknut.url https://github.com/azahar-emu/oaknut.git
    for m in fmt mcl robin-map oaknut; do
        git -C "$SRC" submodule update --depth 1 "externals/$m" || git -C "$SRC" submodule update "externals/$m" || true
    done
    if [ ! -f "$SRC/externals/oaknut/include/oaknut/code_block.hpp" ]; then
        rm -rf "$SRC/externals/oaknut"
        git clone --depth 1 https://github.com/azahar-emu/oaknut.git "$SRC/externals/oaknut"
    fi
fi
echo "==> dynarmic $(git -C "$SRC" rev-parse --short HEAD), oaknut $(git -C "$SRC/externals/oaknut" rev-parse --short HEAD 2>/dev/null || echo '?')"

python3 - "$SRC" <<'PY'
import pathlib, sys
S = pathlib.Path(sys.argv[1])
def sub(rel, old, new, every=False):
    p = S / rel
    t = p.read_text()
    if new in t:
        return
    if old not in t:
        sys.exit("patch: %s: anchor not found: %r" % (rel, old[:70]))
    t = t.replace(old, new) if every else t.replace(old, new, 1)
    p.write_text(t)

cb = "externals/oaknut/include/oaknut/code_block.hpp"
sub(cb, "namespace oaknut {\n\nclass CodeBlock {",
    "#if defined(HUSK_XMEM)\n"
    "extern \"C\" bool husk_dynarmic_code_alloc(std::size_t size, std::uint32_t** rx, std::uint32_t** rw);\n"
    "extern \"C\" void husk_dynarmic_code_flush(const void* rx, std::size_t size);\n"
    "#endif\n\nnamespace oaknut {\n\nclass CodeBlock {")
sub(cb, "        : m_size(size)\n    {\n",
    "        : m_size(size)\n    {\n"
    "#if defined(HUSK_XMEM)\n"
    "        if (!husk_dynarmic_code_alloc(size, &m_memory, &m_wmemory))\n"
    "            throw std::bad_alloc{};\n"
    "        return;\n"
    "#endif\n")
sub(cb, "    ~CodeBlock()\n    {\n",
    "    ~CodeBlock()\n    {\n#if defined(HUSK_XMEM)\n        return;\n#endif\n")
sub(cb, "    std::uint32_t* ptr() const\n    {\n        return m_memory;\n    }\n",
    "    std::uint32_t* ptr() const\n    {\n        return m_memory;\n    }\n\n"
    "    std::uint32_t* wptr() const\n    {\n        return m_wmemory ? m_wmemory : m_memory;\n    }\n")
sub(cb, "    void protect()\n    {\n",
    "    void protect()\n    {\n#if defined(HUSK_XMEM)\n        return;\n#endif\n")
sub(cb, "    void unprotect()\n    {\n",
    "    void unprotect()\n    {\n#if defined(HUSK_XMEM)\n        return;\n#endif\n")
sub(cb, "    void invalidate(std::uint32_t* mem, std::size_t size)\n    {\n",
    "    void invalidate(std::uint32_t* mem, std::size_t size)\n    {\n"
    "#if defined(HUSK_XMEM)\n        husk_dynarmic_code_flush(mem, size);\n        return;\n#endif\n")
sub(cb, "    std::uint32_t* m_memory;\n",
    "    std::uint32_t* m_memory;\n    std::uint32_t* m_wmemory = nullptr;\n")

asp = "src/dynarmic/backend/arm64/address_space.cpp"
sub(asp, "code(mem.ptr(), mem.ptr())", "code(mem.wptr(), mem.ptr())")
sub(asp, "CodeGenerator c{mem.ptr(), mem.ptr()};", "CodeGenerator c{mem.wptr(), mem.ptr()};", every=True)
# A full code cache was emptied on the spot, inside a run, which leaves that run's return stack buffer (set up when
# the run starts) pointing into code about to be overwritten. Husk is asked first: it has the run stop and empties the
# cache between runs, or moves the thread to a Jit with a bigger cache (husk-tl-arm32-dyn.cpp).
sub(asp, "namespace Dynarmic::Backend::Arm64 {\n\nAddressSpace::AddressSpace(",
    "extern \"C\" bool husk_dynarmic_cache_full(const void* rx, std::size_t remaining);\n\n"
    "namespace Dynarmic::Backend::Arm64 {\n\nAddressSpace::AddressSpace(")
sub(asp, "    if (GetRemainingSize() < 1024 * 1024) {\n        ClearCache();\n    }\n",
    "    if (GetRemainingSize() < 1024 * 1024) {\n"
    "        if (!husk_dynarmic_cache_full(mem.ptr(), GetRemainingSize())) {\n"
    "            ClearCache();\n"
    "        }\n"
    "    }\n")
sl = "src/dynarmic/common/spin_lock_arm64.cpp"
sub(sl, "code{mem.ptr(), mem.ptr()}", "code{mem.wptr(), mem.ptr()}")
# The spin lock's code block was a global, so it asked for JIT memory while the app was starting,
# before StikJIT attached: that failed (bad_alloc in a static constructor) and Husk died at launch.
# Build it the first time a lock is taken instead, which is inside a running Jit.
sub(sl, "std::once_flag flag;\nSpinLockImpl impl;\n",
    "std::once_flag flag;\nSpinLockImpl* g_impl;\n"
    "void husk_spin_init() { g_impl = new SpinLockImpl(); g_impl->Initialize(); }\n")
sub(sl, "    std::call_once(flag, &SpinLockImpl::Initialize, impl);\n    impl.lock(&storage);",
    "    std::call_once(flag, husk_spin_init);\n    g_impl->lock(&storage);")
sub(sl, "    std::call_once(flag, &SpinLockImpl::Initialize, impl);\n    impl.unlock(&storage);",
    "    std::call_once(flag, husk_spin_init);\n    g_impl->unlock(&storage);")
print("dynarmic: Husk patches applied")
PY

BOOST_DIR="$(ls -d "$(brew --prefix boost)"/lib/cmake/Boost-* 2>/dev/null | head -1 || true)"
cmake -S "$SRC" -B "$B" -G Ninja \
    -DCMAKE_SYSTEM_NAME=iOS -DCMAKE_OSX_SYSROOT=iphoneos -DCMAKE_OSX_ARCHITECTURES=arm64 \
    -DCMAKE_OSX_DEPLOYMENT_TARGET=15.5 -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_CXX_FLAGS="-DHUSK_XMEM" \
    -DDYNARMIC_FRONTENDS=A32 -DDYNARMIC_TESTS=OFF -DBUILD_TESTING=OFF \
    -DDYNARMIC_WARNINGS_AS_ERRORS=OFF -DDYNARMIC_USE_PRECOMPILED_HEADERS=OFF \
    -DDYNARMIC_USE_BUNDLED_EXTERNALS=ON -DDYNARMIC_ENABLE_CPU_FEATURE_DETECTION=OFF \
    -DMACH_EXC_DEFS_DIR=MACH_EXC_DEFS_DIR-NOTFOUND \
    -DCMAKE_FIND_ROOT_PATH_MODE_PACKAGE=BOTH -DCMAKE_FIND_ROOT_PATH_MODE_INCLUDE=BOTH \
    -DBoost_INCLUDE_DIR="$(brew --prefix boost)/include" ${BOOST_DIR:+-DBoost_DIR="$BOOST_DIR"}
ninja -C "$B" dynarmic mcl fmt

mkdir -p "$OUT/lib" "$OUT/include/dynarmic-src"
for lib in dynarmic mcl fmt; do
    f="$(find "$B" -name "lib$lib.a" | head -1)"
    [ -n "$f" ] || { echo "build_dynarmic_ios: lib$lib.a was not built" >&2; exit 1; }
    cp "$f" "$OUT/lib/"
done
rsync -a --include='*/' --include='*.h' --include='*.hpp' --exclude='*' "$SRC/src/" "$OUT/include/dynarmic-src/"
rsync -a --include='*/' --include='*.h' --include='*.hpp' --exclude='*' "$SRC/externals/mcl/include/" "$OUT/include/dynarmic-src/"
touch "$OUT/lib/.dynarmic-v3"
echo "==> $(ls -lh "$OUT"/lib/libdynarmic.a | awk '{print $5}') libdynarmic.a staged to $OUT/lib"
