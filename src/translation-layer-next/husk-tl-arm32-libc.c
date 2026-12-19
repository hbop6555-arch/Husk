/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * What a 32-bit Android game imports, for code running in the 32-bit guest (husk-tl-arm32.c, Dynarmic).
 *
 * Guest memory is one flat block, so a guest pointer is the block's base plus a 32-bit offset and host code reads
 * guest data in place: a string, a vertex array, a file buffer. What differs is the layout of what the guest
 * declares (32-bit long and pointers, Linux's struct stat, sockaddr, errno numbers, open flags) and the calling
 * convention (armeabi soft-float: floats and doubles travel in core registers). Every function here reads its
 * arguments from the guest's registers and stack and leaves its result in r0 (r1).
 *
 * Armbat (github.com/dima-xd/armbat, Apache-2.0), which runs 32-bit Android games on Dynarmic, was the reference
 * for which of these games need and how bionic lays them out.
 */
#define _DARWIN_C_SOURCE
#include "husk-tl-arm32-x.h"
#include "husk-tl-arm32.h"
#include "husk-tl-audio.h"
#include "husk-tl-bionic.h"
#include "husk-tl-ss2012-server.h"

#include <arpa/inet.h>
#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <math.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <sched.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/select.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/uio.h>
#include <time.h>
#include <unistd.h>
#include <wchar.h>
#include <wctype.h>
#include <zlib.h>

#pragma clang diagnostic ignored "-Wformat-nonliteral"
#pragma clang diagnostic ignored "-Wunused-parameter"

const char *tl_path_resolve(const char *path, char *buf, size_t n);   /* husk-tl-bionic-io.c */

/* ------------------------------------------------------------------ guest memory */

static inline uint8_t *H(uint32_t va) { return va ? tl_a32_host(va) : NULL; }
static inline const char *S(uint32_t va) { return (const char *)H(va); }
static inline uint32_t VA(const void *host) { return host ? tl_a32_guest_of(host) : 0; }
static inline uint32_t ld32(uint32_t va) { uint32_t v = 0; uint8_t *p = H(va); if (p) memcpy(&v, p, 4); return v; }
static inline void st32(uint32_t va, uint32_t v) { uint8_t *p = H(va); if (p) memcpy(p, &v, 4); }
static inline void st16(uint32_t va, uint16_t v) { uint8_t *p = H(va); if (p) memcpy(p, &v, 2); }
static inline void st64(uint32_t va, uint64_t v) { uint8_t *p = H(va); if (p) memcpy(p, &v, 8); }
static inline float F(uint32_t b) { float f; memcpy(&f, &b, 4); return f; }
static inline uint32_t FB(float f) { uint32_t b; memcpy(&b, &f, 4); return b; }
static inline double D(uint32_t lo, uint32_t hi) { uint64_t b = ((uint64_t)hi << 32) | lo; double d; memcpy(&d, &b, 8); return d; }
static inline void RD(a32dyn_cpu *c, double d) { uint64_t b; memcpy(&b, &d, 8); c->r[0] = (uint32_t)b; c->r[1] = (uint32_t)(b >> 32); }
static inline void R64(a32dyn_cpu *c, uint64_t v) { c->r[0] = (uint32_t)v; c->r[1] = (uint32_t)(v >> 32); }

/* Argument k of a call whose arguments are all 4 bytes: r0-r3, then the stack. */
static inline uint32_t ARG(const a32dyn_cpu *c, int k) { return k < 4 ? c->r[k] : ld32(c->r[13] + 4u * (uint32_t)(k - 4)); }

static uint32_t gstrdup(const char *s)
{
    if (!s) return 0;
    size_t n = strlen(s) + 1;
    uint32_t p = a32x_malloc((uint32_t)n);
    if (p) memcpy(H(p), s, n);
    return p;
}

/* A string the guest keeps (strerror, a GL string): copied once into guest memory per distinct text. */
static uint32_t gconst(const char *s)
{
    static pthread_mutex_t lk = PTHREAD_MUTEX_INITIALIZER;
    static struct { char *text; uint32_t va; } tab[128];
    static int n;
    if (!s) return 0;
    pthread_mutex_lock(&lk);
    uint32_t va = 0;
    for (int i = 0; i < n; i++) if (!strcmp(tab[i].text, s)) { va = tab[i].va; break; }
    if (!va) {
        size_t len = strlen(s) + 1;
        va = tl_a32_alloc((uint32_t)len);
        if (va) memcpy(H(va), s, len);
        if (va && n < 128) { tab[n].text = strdup(s); tab[n].va = va; n++; }
    }
    pthread_mutex_unlock(&lk);
    return va;
}

/* ------------------------------------------------------------------ arguments past the fixed ones */

void a32x_args_regs(a32x_args *a, const a32dyn_cpu *c, int first_reg)
{
    a->c = c; a->ncrn = first_reg; a->mem = c->r[13]; a->va = false;
}
void a32x_args_va(a32x_args *a, uint32_t ap) { a->c = NULL; a->ncrn = 4; a->mem = ap; a->va = true; }
uint32_t a32x_arg32(a32x_args *a)
{
    if (!a->va && a->ncrn < 4) return a->c->r[a->ncrn++];
    uint32_t v = ld32(a->mem); a->mem += 4; return v;
}
uint64_t a32x_arg64(a32x_args *a)
{
    if (!a->va && a->ncrn < 4) {
        a->ncrn = (a->ncrn + 1) & ~1;
        if (a->ncrn <= 2) {
            uint64_t v = a->c->r[a->ncrn] | ((uint64_t)a->c->r[a->ncrn + 1] << 32);
            a->ncrn += 2;
            return v;
        }
        a->ncrn = 4;
    }
    a->mem = (a->mem + 7u) & ~7u;
    uint64_t v = ld32(a->mem) | ((uint64_t)ld32(a->mem + 4) << 32);
    a->mem += 8;
    return v;
}

/* ------------------------------------------------------------------ errno */

static int linux_errno(int e)
{
    switch (e) {
    case EAGAIN: return 11; case EINPROGRESS: return 115; case EALREADY: return 114; case ENOTSOCK: return 88;
    case EDESTADDRREQ: return 89; case EMSGSIZE: return 90; case EPROTOTYPE: return 91; case ENOPROTOOPT: return 92;
    case EPROTONOSUPPORT: return 93; case EOPNOTSUPP: return 95; case EAFNOSUPPORT: return 97; case EADDRINUSE: return 98;
    case EADDRNOTAVAIL: return 99; case ENETDOWN: return 100; case ENETUNREACH: return 101; case ECONNABORTED: return 103;
    case ECONNRESET: return 104; case ENOBUFS: return 105; case EISCONN: return 106; case ENOTCONN: return 107;
    case ETIMEDOUT: return 110; case ECONNREFUSED: return 111; case EHOSTUNREACH: return 113; case ENAMETOOLONG: return 36;
    case ENOSYS: return 38; case ENOTEMPTY: return 39; case ELOOP: return 40;
    default: return e <= 34 ? e : 22;
    }
}
static _Thread_local uint32_t t_errno;
static uint32_t errno_va(void)
{
    if (!t_errno) t_errno = tl_a32_alloc(16);
    return t_errno;
}
static void set_errno(int host_errno) { st32(errno_va(), (uint32_t)linux_errno(host_errno)); }
/* A host call's result: -1 and errno set, as the guest's libc would. */
static uint32_t ret_errno(long r) { if (r < 0) set_errno(errno); return (uint32_t)r; }
static void x___errno(a32dyn_cpu *c, void *d) { c->r[0] = errno_va(); }

/* ------------------------------------------------------------------ heap */

/* Size classes, each block led by an 8-byte header, freed blocks kept per class. The loader's bump allocator
 * (tl_a32_alloc) supplies the memory. The classes are 16-byte steps up to 128, then eight steps to each doubling
 * (144, 160 .. 256, 288 .. 512, ...), so a block is at most an eighth larger than asked. They were powers of two: Unreal
 * Engine 3 asks for 2^n bytes plus its own 24-byte header all the time, each of which took 2^(n+1) (512 KiB of texture
 * in a 1 MiB block), and Batman: Arkham City Lockdown used the whole guest heap up while loading. */
#define NCLS 192
#define HEAP_MAGIC 0xA32A110Cu
static pthread_mutex_t g_heap_lk = PTHREAD_MUTEX_INITIALIZER;
static uint32_t g_free[NCLS];

static uint32_t class_size(uint32_t k)
{
    if (k < 8) return 16u * (k + 1);
    uint32_t e = (k - 8) / 8, s = (k - 8) % 8;
    return (128u << e) + (16u << e) * (s + 1);
}
static int size_class(uint32_t n)      /* the smallest class that holds n bytes (n at most 1 GiB) */
{
    if (n <= 128) return n ? (int)((n + 15) / 16) - 1 : 0;
    uint32_t e = (uint32_t)(31 - __builtin_clz(n - 1)) - 7;     /* 128 << e < n <= 256 << e */
    uint32_t step = 16u << e, s = (n - (128u << e) + step - 1) / step - 1;
    int k = (int)(8 + e * 8 + s);
    return k < NCLS ? k : NCLS - 1;
}
uint32_t a32x_malloc(uint32_t n)
{
    if (n > (1u << 30)) return 0;
    int k = size_class(n ? n : 1);
    uint32_t p = 0;
    pthread_mutex_lock(&g_heap_lk);
    if (g_free[k]) { p = g_free[k]; g_free[k] = ld32(p); }
    pthread_mutex_unlock(&g_heap_lk);
    if (!p) {
        uint32_t b = tl_a32_alloc(class_size((uint32_t)k) + 16u);
        if (!b) { tl_log_line("a32: guest heap full (%u bytes wanted)", n); return 0; }
        p = b + 16u;
    }
    st32(p - 8, (uint32_t)k);
    st32(p - 4, HEAP_MAGIC);
    return p;
}
static uint32_t block_cap(uint32_t p)
{
    if (!p || ld32(p - 4) != HEAP_MAGIC) return 0;
    uint32_t k = ld32(p - 8);
    return k < NCLS ? class_size(k) : 0;
}
void a32x_free(uint32_t p)
{
    if (!block_cap(p)) return;   /* not ours (the loader's memory, a static) or freed already */
    uint32_t k = ld32(p - 8);
    st32(p - 4, 0);
    pthread_mutex_lock(&g_heap_lk);
    st32(p, g_free[k]);
    g_free[k] = p;
    pthread_mutex_unlock(&g_heap_lk);
}
static uint32_t a32x_realloc(uint32_t p, uint32_t n)
{
    if (!p) return a32x_malloc(n);
    if (!n) { a32x_free(p); return 0; }
    uint32_t cap = block_cap(p);
    if (cap && n <= cap) return p;
    uint32_t q = a32x_malloc(n);
    if (!q) return 0;
    memmove(H(q), H(p), cap ? cap : n);
    a32x_free(p);
    return q;
}
static uint32_t aligned_alloc32(uint32_t align, uint32_t n)
{
    if (align <= 16) return a32x_malloc(n);
    uint32_t b = tl_a32_alloc(n + align);
    return b ? (b + align - 1) & ~(align - 1) : 0;
}
static void x_malloc(a32dyn_cpu *c, void *d) { c->r[0] = a32x_malloc(c->r[0]); }
static void x_free(a32dyn_cpu *c, void *d) { a32x_free(c->r[0]); }
static void x_calloc(a32dyn_cpu *c, void *d)
{
    uint64_t n = (uint64_t)c->r[0] * c->r[1];
    uint32_t p = n > (1u << 30) ? 0 : a32x_malloc((uint32_t)n);
    if (p) memset(H(p), 0, (size_t)n);
    c->r[0] = p;
}
static void x_realloc(a32dyn_cpu *c, void *d) { c->r[0] = a32x_realloc(c->r[0], c->r[1]); }
static void x_memalign(a32dyn_cpu *c, void *d) { c->r[0] = aligned_alloc32(c->r[0], c->r[1]); }
static void x_posix_memalign(a32dyn_cpu *c, void *d)
{
    uint32_t p = aligned_alloc32(c->r[1], c->r[2]);
    st32(c->r[0], p);
    c->r[0] = p ? 0 : 12;
}
static void x_malloc_usable_size(a32dyn_cpu *c, void *d) { c->r[0] = block_cap(c->r[0]); }

/* ------------------------------------------------------------------ strings and conversions */

static void x_strcat(a32dyn_cpu *c, void *d)
{
    char *a = (char *)H(c->r[0]); const char *b = S(c->r[1]);
    if (a && b) strcat(a, b);
}
static void x_strncat(a32dyn_cpu *c, void *d)
{
    char *a = (char *)H(c->r[0]); const char *b = S(c->r[1]);
    if (a && b) strncat(a, b, c->r[2]);
}
static void x_strchr(a32dyn_cpu *c, void *d) { const char *s = S(c->r[0]); c->r[0] = s ? VA(strchr(s, (int)c->r[1])) : 0; }
static void x_strrchr(a32dyn_cpu *c, void *d) { const char *s = S(c->r[0]); c->r[0] = s ? VA(strrchr(s, (int)c->r[1])) : 0; }
static void x_strstr(a32dyn_cpu *c, void *d)
{
    const char *a = S(c->r[0]), *b = S(c->r[1]);
    c->r[0] = a && b ? VA(strstr(a, b)) : 0;
}
static void x_strcasestr(a32dyn_cpu *c, void *d)
{
    const char *a = S(c->r[0]), *b = S(c->r[1]);
    c->r[0] = a && b ? VA(strcasestr(a, b)) : 0;
}
static void x_strpbrk(a32dyn_cpu *c, void *d)
{
    const char *a = S(c->r[0]), *b = S(c->r[1]);
    c->r[0] = a && b ? VA(strpbrk(a, b)) : 0;
}
static void x_strspn(a32dyn_cpu *c, void *d) { const char *a = S(c->r[0]), *b = S(c->r[1]); c->r[0] = a && b ? (uint32_t)strspn(a, b) : 0; }
static void x_strcspn(a32dyn_cpu *c, void *d) { const char *a = S(c->r[0]), *b = S(c->r[1]); c->r[0] = a && b ? (uint32_t)strcspn(a, b) : 0; }
static void x_strcasecmp(a32dyn_cpu *c, void *d) { const char *a = S(c->r[0]), *b = S(c->r[1]); c->r[0] = (uint32_t)strcasecmp(a ? a : "", b ? b : ""); }
static void x_strncasecmp(a32dyn_cpu *c, void *d) { const char *a = S(c->r[0]), *b = S(c->r[1]); c->r[0] = (uint32_t)strncasecmp(a ? a : "", b ? b : "", c->r[2]); }
static void x_strcoll(a32dyn_cpu *c, void *d) { const char *a = S(c->r[0]), *b = S(c->r[1]); c->r[0] = (uint32_t)strcmp(a ? a : "", b ? b : ""); }
static void x_strdup(a32dyn_cpu *c, void *d) { c->r[0] = gstrdup(S(c->r[0])); }
static void x_strndup(a32dyn_cpu *c, void *d)
{
    const char *s = S(c->r[0]);
    if (!s) { c->r[0] = 0; return; }
    size_t n = strnlen(s, c->r[1]);
    uint32_t p = a32x_malloc((uint32_t)n + 1);
    if (p) { memcpy(H(p), s, n); H(p)[n] = 0; }
    c->r[0] = p;
}
static void x_strnlen(a32dyn_cpu *c, void *d) { const char *s = S(c->r[0]); c->r[0] = s ? (uint32_t)strnlen(s, c->r[1]) : 0; }
static void x_strlcpy(a32dyn_cpu *c, void *d)
{
    char *a = (char *)H(c->r[0]); const char *b = S(c->r[1]);
    c->r[0] = a && b ? (uint32_t)strlcpy(a, b, c->r[2]) : 0;
}
static void x_strlcat(a32dyn_cpu *c, void *d)
{
    char *a = (char *)H(c->r[0]); const char *b = S(c->r[1]);
    c->r[0] = a && b ? (uint32_t)strlcat(a, b, c->r[2]) : 0;
}
static _Thread_local uint32_t t_strtok;
static void x_strtok(a32dyn_cpu *c, void *d)
{
    uint32_t s = c->r[0] ? c->r[0] : t_strtok;
    const char *delim = S(c->r[1]);
    if (!s || !delim) { c->r[0] = 0; return; }
    char *p = (char *)H(s);
    p += strspn(p, delim);
    if (!*p) { t_strtok = 0; c->r[0] = 0; return; }
    char *e = p + strcspn(p, delim);
    if (*e) { *e = 0; t_strtok = VA(e + 1); } else t_strtok = 0;
    c->r[0] = VA(p);
}
static void x_strtok_r(a32dyn_cpu *c, void *d)
{
    uint32_t s = c->r[0] ? c->r[0] : ld32(c->r[2]);
    const char *delim = S(c->r[1]);
    if (!s || !delim) { c->r[0] = 0; return; }
    char *p = (char *)H(s);
    p += strspn(p, delim);
    if (!*p) { st32(c->r[2], 0); c->r[0] = 0; return; }
    char *e = p + strcspn(p, delim);
    if (*e) { *e = 0; st32(c->r[2], VA(e + 1)); } else st32(c->r[2], VA(e));
    c->r[0] = VA(p);
}
static void x_memchr(a32dyn_cpu *c, void *d) { uint8_t *p = H(c->r[0]); c->r[0] = p ? VA(memchr(p, (int)c->r[1], c->r[2])) : 0; }
static void x_memrchr(a32dyn_cpu *c, void *d)
{
    uint8_t *p = H(c->r[0]);
    uint32_t n = c->r[2], r = 0;
    if (p) for (uint32_t i = n; i > 0; i--) if (p[i - 1] == (uint8_t)c->r[1]) { r = c->r[0] + i - 1; break; }
    c->r[0] = r;
}
static void x_strerror(a32dyn_cpu *c, void *d) { c->r[0] = gconst(strerror((int)c->r[0] == 11 ? EAGAIN : (int)c->r[0])); }
/* int strerror_r(int, char *, size_t): bionic's is the POSIX one (Haxe/OpenFL's lime-legacy imports it) */
static void x_strerror_r(a32dyn_cpu *c, void *d)
{
    char *b = (char *)H(c->r[1]); uint32_t n = c->r[2];
    if (b && n) snprintf(b, n, "%s", strerror((int)c->r[0] == 11 ? EAGAIN : (int)c->r[0]));
    c->r[0] = 0;
}
/* basename: bionic's returns its own buffer, with trailing slashes dropped ("/a/b/" -> "b", "" -> ".") */
static _Thread_local uint32_t t_base;
static void x_basename(a32dyn_cpu *c, void *d)
{
    if (!t_base) t_base = tl_a32_alloc(1024);
    char *out = (char *)H(t_base);
    const char *p = c->r[0] ? S(c->r[0]) : NULL;
    if (!out) { c->r[0] = 0; return; }
    if (!p || !p[0]) { strcpy(out, "."); c->r[0] = t_base; return; }
    size_t e = strlen(p);
    while (e > 1 && p[e - 1] == '/') e--;
    size_t b = e;
    while (b > 0 && p[b - 1] != '/') b--;
    size_t k = e - b; if (k > 1023) k = 1023;
    if (k == 0) { strcpy(out, "/"); } else { memcpy(out, p + b, k); out[k] = 0; }
    c->r[0] = t_base;
}
static void x_atoi(a32dyn_cpu *c, void *d) { const char *s = S(c->r[0]); c->r[0] = s ? (uint32_t)atoi(s) : 0; }
static void x_atol(a32dyn_cpu *c, void *d) { const char *s = S(c->r[0]); c->r[0] = s ? (uint32_t)(int32_t)atol(s) : 0; }
static void x_atoll(a32dyn_cpu *c, void *d) { const char *s = S(c->r[0]); R64(c, s ? (uint64_t)atoll(s) : 0); }
static void x_atof(a32dyn_cpu *c, void *d) { const char *s = S(c->r[0]); RD(c, s ? atof(s) : 0.0); }
static void put_end(uint32_t endp_va, const char *s0, char *end, uint32_t s_va)
{
    if (endp_va) st32(endp_va, end ? s_va + (uint32_t)(end - s0) : s_va);
}
static void x_strtol(a32dyn_cpu *c, void *d)
{
    const char *s = S(c->r[0]); char *e = NULL;
    long long v = s ? strtoll(s, &e, (int)c->r[2]) : 0;
    if (v > INT32_MAX) v = INT32_MAX;
    if (v < INT32_MIN) v = INT32_MIN;
    put_end(c->r[1], s, e, c->r[0]);
    c->r[0] = (uint32_t)(int32_t)v;
}
static void x_strtoul(a32dyn_cpu *c, void *d)
{
    const char *s = S(c->r[0]); char *e = NULL;
    unsigned long long v = s ? strtoull(s, &e, (int)c->r[2]) : 0;
    if (v > UINT32_MAX && !(s && strchr(s, '-'))) v = UINT32_MAX;
    put_end(c->r[1], s, e, c->r[0]);
    c->r[0] = (uint32_t)v;
}
static void x_strtoll(a32dyn_cpu *c, void *d)
{
    const char *s = S(c->r[0]); char *e = NULL;
    long long v = s ? strtoll(s, &e, (int)c->r[2]) : 0;
    put_end(c->r[1], s, e, c->r[0]);
    R64(c, (uint64_t)v);
}
static void x_strtoull(a32dyn_cpu *c, void *d)
{
    const char *s = S(c->r[0]); char *e = NULL;
    unsigned long long v = s ? strtoull(s, &e, (int)c->r[2]) : 0;
    put_end(c->r[1], s, e, c->r[0]);
    R64(c, v);
}
static void x_strtod(a32dyn_cpu *c, void *d)
{
    const char *s = S(c->r[0]); char *e = NULL;
    double v = s ? strtod(s, &e) : 0;
    put_end(c->r[1], s, e, c->r[0]);
    RD(c, v);
}
static void x_strtof(a32dyn_cpu *c, void *d)
{
    const char *s = S(c->r[0]); char *e = NULL;
    float v = s ? strtof(s, &e) : 0;
    put_end(c->r[1], s, e, c->r[0]);
    c->r[0] = FB(v);
}
static void x_abs(a32dyn_cpu *c, void *d) { int32_t v = (int32_t)c->r[0]; c->r[0] = (uint32_t)(v < 0 ? -v : v); }
static void x_toupper(a32dyn_cpu *c, void *d) { int v = (int)c->r[0]; c->r[0] = (uint32_t)(v >= 0 && v < 256 ? toupper(v) : v); }
static void x_tolower(a32dyn_cpu *c, void *d) { int v = (int)c->r[0]; c->r[0] = (uint32_t)(v >= 0 && v < 256 ? tolower(v) : v); }
#define CTYPE(nm) static void x_##nm(a32dyn_cpu *c, void *d) { int v = (int)c->r[0]; c->r[0] = (uint32_t)(v >= 0 && v < 128 ? (nm(v) != 0) : 0); }
CTYPE(isalpha) CTYPE(isdigit) CTYPE(isspace) CTYPE(isupper) CTYPE(islower) CTYPE(isalnum) CTYPE(isxdigit)
CTYPE(ispunct) CTYPE(isprint) CTYPE(iscntrl) CTYPE(isgraph)

/* ------------------------------------------------------------------ printf and scanf */

/* Some loaded library imports wcslen: its strings are wide (wchar_t is 32 bits on Android), and a %ls argument of its
 * printf is one of them. A library that never touches wide strings gets bionic's old rule, %ls read as %s: Batman:
 * Arkham City Lockdown's engine rewrites every %s to %ls and passes char strings, which newer bionic rejects (-1) until
 * the engine's doubling buffer runs out of memory. */
static atomic_bool g_wide_user;
typedef struct { char *b; size_t n, cap; } sbuf;
static void sb_put(sbuf *s, const char *p, size_t k)
{
    if (s->n + k + 1 > s->cap) {
        size_t nc = s->cap ? s->cap : 256;
        while (nc < s->n + k + 1) nc *= 2;
        char *nb = realloc(s->b, nc);
        if (!nb) return;
        s->b = nb; s->cap = nc;
    }
    memcpy(s->b + s->n, p, k);
    s->n += k;
    s->b[s->n] = 0;
}
static void sb_fmt(sbuf *s, const char *spec, ...)
{
    char tmp[512];
    va_list ap;
    va_start(ap, spec);
    int k = vsnprintf(tmp, sizeof(tmp), spec, ap);
    va_end(ap);
    if (k < 0) return;
    if ((size_t)k < sizeof(tmp)) { sb_put(s, tmp, (size_t)k); return; }
    char *big = malloc((size_t)k + 1);
    if (!big) return;
    va_start(ap, spec);
    vsnprintf(big, (size_t)k + 1, spec, ap);
    va_end(ap);
    sb_put(s, big, (size_t)k);
    free(big);
}

/* printf's format, with its arguments read from the guest */
static void a32_format(sbuf *out, const char *fmt, a32x_args *ar)
{
    if (!fmt) return;
    const char *p = fmt;
    while (*p) {
        if (*p != '%') {
            const char *q = strchr(p, '%');
            size_t k = q ? (size_t)(q - p) : strlen(p);
            sb_put(out, p, k);
            p += k;
            continue;
        }
        const char *start = p++;
        if (*p == '%') { sb_put(out, "%", 1); p++; continue; }
        char spec[64]; size_t sl = 0;
#define ADD(ch) do { if (sl < sizeof(spec) - 8) spec[sl++] = (char)(ch); } while (0)
        ADD('%');
        while (*p && strchr("-+ #0'", *p)) { ADD(*p); p++; }
        if (*p == '*') {
            int w = (int)a32x_arg32(ar); p++;
            char t[16]; snprintf(t, sizeof(t), "%d", w);
            for (char *q = t; *q; q++) ADD(*q);
        } else while (isdigit((unsigned char)*p)) { ADD(*p); p++; }
        if (*p == '.') {
            ADD('.'); p++;
            if (*p == '*') {
                int pr = (int)a32x_arg32(ar); p++;
                char t[16]; snprintf(t, sizeof(t), "%d", pr);
                for (char *q = t; *q; q++) ADD(*q);
            } else while (isdigit((unsigned char)*p)) { ADD(*p); p++; }
        }
        int len = 0;   /* 0 int, 1 long (32 bits here), 2 long long, 3 short, 4 char, 7 long double (a double here) */
        for (;;) {
            if (*p == 'h') { len = len == 3 ? 4 : 3; p++; }
            else if (*p == 'l') { len = len == 1 ? 2 : 1; p++; }
            else if (*p == 'q' || *p == 'j') { len = 2; p++; }
            else if (*p == 'z' || *p == 't') { len = 1; p++; }
            else if (*p == 'L') { len = 7; p++; }
            else break;
        }
        char cv = *p ? *p++ : 0;
        switch (cv) {
        case 'd': case 'i': {
            long long v;
            if (len == 2) v = (long long)a32x_arg64(ar);
            else {
                int32_t x = (int32_t)a32x_arg32(ar);
                v = len == 3 ? (short)x : len == 4 ? (signed char)x : x;
            }
            ADD('l'); ADD('l'); ADD(cv); spec[sl] = 0;
            sb_fmt(out, spec, v);
            break;
        }
        case 'u': case 'o': case 'x': case 'X': {
            unsigned long long v;
            if (len == 2) v = a32x_arg64(ar);
            else {
                uint32_t x = a32x_arg32(ar);
                v = len == 3 ? (unsigned short)x : len == 4 ? (unsigned char)x : x;
            }
            ADD('l'); ADD('l'); ADD(cv); spec[sl] = 0;
            sb_fmt(out, spec, v);
            break;
        }
        case 'c': ADD('c'); spec[sl] = 0; sb_fmt(out, spec, (int)a32x_arg32(ar)); break;
        case 's': {
            uint32_t va = a32x_arg32(ar);
            const char *s = va ? S(va) : NULL;
            ADD('s'); spec[sl] = 0;
            uint32_t w0 = len == 1 && s && atomic_load(&g_wide_user) ? ld32(va) : 0x110000u;
            if (w0 < 0x110000u) {                 /* %ls of a wide-string game: the text as UTF-8 (a char string of three
                                                     or more bytes is no code point and takes the usual path) */
                char u[1024]; size_t k = 0;
                for (uint32_t i = 0, w; k + 5 < sizeof(u) && (w = ld32(va + 4u * i)) != 0 && w < 0x110000u; i++) {
                    if (w < 0x80) u[k++] = (char)w;
                    else if (w < 0x800) { u[k++] = (char)(0xC0 | w >> 6); u[k++] = (char)(0x80 | (w & 63)); }
                    else if (w < 0x10000) { u[k++] = (char)(0xE0 | w >> 12); u[k++] = (char)(0x80 | ((w >> 6) & 63)); u[k++] = (char)(0x80 | (w & 63)); }
                    else { u[k++] = (char)(0xF0 | w >> 18); u[k++] = (char)(0x80 | ((w >> 12) & 63)); u[k++] = (char)(0x80 | ((w >> 6) & 63)); u[k++] = (char)(0x80 | (w & 63)); }
                }
                u[k] = 0;
                sb_fmt(out, spec, u);
                break;
            }
            sb_fmt(out, spec, s ? s : "(null)");
            break;
        }
        case 'p': sb_fmt(out, "0x%x", a32x_arg32(ar)); break;
        case 'f': case 'F': case 'e': case 'E': case 'g': case 'G': case 'a': case 'A': {
            uint64_t b = a32x_arg64(ar);
            double v; memcpy(&v, &b, 8);
            ADD(cv); spec[sl] = 0;
            sb_fmt(out, spec, v);
            break;
        }
        case 'n': st32(a32x_arg32(ar), (uint32_t)out->n); break;
        default: sb_put(out, start, (size_t)(p - start)); break;
        }
#undef ADD
    }
}

/* the formatted text into a guest buffer of size n (snprintf's rule: the full length is returned) */
static uint32_t format_to(uint32_t dst, uint32_t n, bool bounded, const char *fmt, a32x_args *ar)
{
    sbuf s = { 0 };
    a32_format(&s, fmt, ar);
    uint8_t *D0 = H(dst);
    if (D0) {
        if (!bounded) memcpy(D0, s.b ? s.b : "", s.n + 1);
        else if (n) { size_t k = s.n < n - 1 ? s.n : n - 1; memcpy(D0, s.b ? s.b : "", k); D0[k] = 0; }
    }
    free(s.b);
    return (uint32_t)s.n;
}
static void x_sprintf(a32dyn_cpu *c, void *d) { a32x_args a; a32x_args_regs(&a, c, 2); c->r[0] = format_to(c->r[0], 0, false, S(c->r[1]), &a); }
static void x_snprintf(a32dyn_cpu *c, void *d) { a32x_args a; a32x_args_regs(&a, c, 3); c->r[0] = format_to(c->r[0], c->r[1], true, S(c->r[2]), &a); }
static void x_vsprintf(a32dyn_cpu *c, void *d) { a32x_args a; a32x_args_va(&a, c->r[2]); c->r[0] = format_to(c->r[0], 0, false, S(c->r[1]), &a); }
static void x_vsnprintf(a32dyn_cpu *c, void *d) { a32x_args a; a32x_args_va(&a, c->r[3]); c->r[0] = format_to(c->r[0], c->r[1], true, S(c->r[2]), &a); }
static void x_asprintf(a32dyn_cpu *c, void *d)
{
    a32x_args a; a32x_args_regs(&a, c, 2);
    sbuf s = { 0 };
    a32_format(&s, S(c->r[1]), &a);
    uint32_t p = gstrdup(s.b ? s.b : "");
    st32(c->r[0], p);
    c->r[0] = (uint32_t)s.n;
    free(s.b);
}

/* the guest's own log lines (printf, fprintf to stdout or stderr, __android_log_print) */
static void guest_log(const char *tag, const char *text)
{
    if (!text) return;
    size_t n = strlen(text);
    while (n && (text[n - 1] == '\n' || text[n - 1] == '\r')) n--;
    if (n) tl_log_line("a32: %s%s%.*s", tag ? tag : "", tag ? ": " : "", (int)n, text);
}
static void x_printf(a32dyn_cpu *c, void *d)
{
    a32x_args a; a32x_args_regs(&a, c, 1);
    sbuf s = { 0 };
    a32_format(&s, S(c->r[0]), &a);
    guest_log("stdout", s.b);
    c->r[0] = (uint32_t)s.n;
    free(s.b);
}
static void x_vprintf(a32dyn_cpu *c, void *d)
{
    a32x_args a; a32x_args_va(&a, c->r[1]);
    sbuf s = { 0 };
    a32_format(&s, S(c->r[0]), &a);
    guest_log("stdout", s.b);
    c->r[0] = (uint32_t)s.n;
    free(s.b);
}
static void x_puts(a32dyn_cpu *c, void *d) { guest_log("stdout", S(c->r[0])); c->r[0] = 1; }
static void x_putchar(a32dyn_cpu *c, void *d) { }
static void x_android_log_print(a32dyn_cpu *c, void *d)
{
    a32x_args a; a32x_args_regs(&a, c, 3);
    sbuf s = { 0 };
    a32_format(&s, S(c->r[2]), &a);
    guest_log(S(c->r[1]), s.b);
    free(s.b);
    c->r[0] = 1;
}
static void x_android_log_vprint(a32dyn_cpu *c, void *d)
{
    a32x_args a; a32x_args_va(&a, c->r[3]);
    sbuf s = { 0 };
    a32_format(&s, S(c->r[2]), &a);
    guest_log(S(c->r[1]), s.b);
    free(s.b);
    c->r[0] = 1;
}
static void x_android_log_write(a32dyn_cpu *c, void *d) { guest_log(S(c->r[1]), S(c->r[2])); c->r[0] = 1; }
static void x_android_log_assert(a32dyn_cpu *c, void *d)
{
    guest_log("assert", S(c->r[2]));
    c->r[15] = tl_a32_sentinel();
}

/* sscanf: what games parse (numbers, words, sets) */
static int a32_scan(const char *in, const char *fmt, a32x_args *ar)
{
    if (!in || !fmt) return -1;
    const char *s = in, *f = fmt;
    int assigned = 0;
    bool any = false;
    while (*f) {
        if (isspace((unsigned char)*f)) { while (isspace((unsigned char)*f)) f++; while (isspace((unsigned char)*s)) s++; continue; }
        if (*f != '%') { if (*s != *f) break; s++; f++; continue; }
        f++;
        if (*f == '%') { while (isspace((unsigned char)*s)) s++; if (*s != '%') break; s++; f++; continue; }
        bool skip = false;
        if (*f == '*') { skip = true; f++; }
        int width = 0;
        while (isdigit((unsigned char)*f)) width = width * 10 + (*f++ - '0');
        int len = 0;   /* 0 int, 3 short, 4 char, 2 long long, 1 long, 7 long double */
        for (;;) {
            if (*f == 'h') { len = len == 3 ? 4 : 3; f++; }
            else if (*f == 'l') { len = len == 1 ? 2 : 1; f++; }
            else if (*f == 'L' || *f == 'q' || *f == 'j') { len = *f == 'L' ? 7 : 2; f++; }
            else if (*f == 'z' || *f == 't') { len = 1; f++; }
            else break;
        }
        char cv = *f ? *f++ : 0;
        if (cv != 'c' && cv != '[' && cv != 'n') while (isspace((unsigned char)*s)) s++;
        if (!*s && cv != 'n') { if (!any) return -1; break; }
        char tok[512];
        size_t maxw = width > 0 && (size_t)width < sizeof(tok) - 1 ? (size_t)width : sizeof(tok) - 1;
        switch (cv) {
        case 'd': case 'i': case 'u': case 'x': case 'X': case 'o': {
            size_t k = strnlen(s, maxw); memcpy(tok, s, k); tok[k] = 0;
            char *e;
            int base = cv == 'd' || cv == 'u' ? 10 : cv == 'o' ? 8 : cv == 'i' ? 0 : 16;
            long long v = (cv == 'u' || cv == 'x' || cv == 'X' || cv == 'o') ? (long long)strtoull(tok, &e, base) : strtoll(tok, &e, base);
            if (e == tok) goto done;
            s += e - tok;
            any = true;
            if (!skip) {
                uint32_t p = a32x_arg32(ar);
                if (len == 2) st64(p, (uint64_t)v);
                else if (len == 3) st16(p, (uint16_t)v);
                else if (len == 4) { uint8_t *q = H(p); if (q) *q = (uint8_t)v; }
                else st32(p, (uint32_t)v);
                assigned++;
            }
            break;
        }
        case 'f': case 'e': case 'g': case 'E': case 'G': case 'a': {
            size_t k = strnlen(s, maxw); memcpy(tok, s, k); tok[k] = 0;
            char *e;
            double v = strtod(tok, &e);
            if (e == tok) goto done;
            s += e - tok;
            any = true;
            if (!skip) {
                uint32_t p = a32x_arg32(ar);
                if (len == 1 || len == 7) { uint64_t b; memcpy(&b, &v, 8); st64(p, b); }
                else st32(p, FB((float)v));
                assigned++;
            }
            break;
        }
        case 's': {
            size_t k = 0;
            while (s[k] && !isspace((unsigned char)s[k]) && (!width || k < (size_t)width)) k++;
            if (!skip) {
                uint8_t *q = H(a32x_arg32(ar));
                if (q) { memcpy(q, s, k); q[k] = 0; }
                assigned++;
            }
            s += k; any = true;
            break;
        }
        case 'c': {
            size_t k = width ? (size_t)width : 1;
            if (strnlen(s, k) < k) goto done;
            if (!skip) { uint8_t *q = H(a32x_arg32(ar)); if (q) memcpy(q, s, k); assigned++; }
            s += k; any = true;
            break;
        }
        case '[': {
            bool neg = false, set[256] = { 0 };
            if (*f == '^') { neg = true; f++; }
            if (*f == ']') { set[(unsigned char)']'] = true; f++; }
            while (*f && *f != ']') {
                if (f[1] == '-' && f[2] && f[2] != ']') { for (int ch = (unsigned char)f[0]; ch <= (unsigned char)f[2]; ch++) set[ch] = true; f += 3; }
                else set[(unsigned char)*f++] = true;
            }
            if (*f == ']') f++;
            size_t k = 0;
            while (s[k] && set[(unsigned char)s[k]] != neg && (!width || k < (size_t)width)) k++;
            if (!k) goto done;
            if (!skip) { uint8_t *q = H(a32x_arg32(ar)); if (q) { memcpy(q, s, k); q[k] = 0; } assigned++; }
            s += k; any = true;
            break;
        }
        case 'n':
            if (!skip) st32(a32x_arg32(ar), (uint32_t)(s - in));
            break;
        default: goto done;
        }
    }
done:
    return assigned;
}
static void x_sscanf(a32dyn_cpu *c, void *d) { a32x_args a; a32x_args_regs(&a, c, 2); c->r[0] = (uint32_t)a32_scan(S(c->r[0]), S(c->r[1]), &a); }
static void x_vsscanf(a32dyn_cpu *c, void *d) { a32x_args a; a32x_args_va(&a, c->r[2]); c->r[0] = (uint32_t)a32_scan(S(c->r[0]), S(c->r[1]), &a); }

/* ------------------------------------------------------------------ stdio */

/* bionic's stdin, stdout and stderr are __sF[0..2], 84 bytes each. A FILE the guest opens is 16 bytes of guest
 * memory holding a magic word and the index of the host FILE. */
#define SF_SIZE 84u
#define FILE_MAGIC 0xF11E0A32u
static uint32_t g_sF;
static FILE *g_files[1024];
static pthread_mutex_t g_files_lk = PTHREAD_MUTEX_INITIALIZER;

static int std_stream(uint32_t fp) { return g_sF && fp >= g_sF && fp < g_sF + 3 * SF_SIZE ? (int)((fp - g_sF) / SF_SIZE) : -1; }
static FILE *host_file(uint32_t fp)
{
    int sn = std_stream(fp);
    if (sn == 0) return stdin;
    if (sn > 0) return NULL;   /* stdout and stderr go to the log */
    if (!fp || ld32(fp) != FILE_MAGIC) return NULL;
    uint32_t i = ld32(fp + 4);
    return i < 1024 ? g_files[i] : NULL;
}
static uint32_t guest_file(FILE *f)
{
    if (!f) return 0;
    pthread_mutex_lock(&g_files_lk);
    int i;
    for (i = 0; i < 1024; i++) if (!g_files[i]) break;
    if (i < 1024) g_files[i] = f;
    pthread_mutex_unlock(&g_files_lk);
    if (i >= 1024) { fclose(f); return 0; }
    uint32_t p = a32x_malloc(16);
    if (!p) { fclose(f); g_files[i] = NULL; return 0; }
    st32(p, FILE_MAGIC); st32(p + 4, (uint32_t)i); st32(p + 8, 0); st32(p + 12, 0);
    /* bionic's FILE keeps its descriptor as a short at +14 (_file), and code reads it there instead of calling
       fileno(): Score!'s CXGSFile_AndroidMemMap mmaps fileno-by-hand of an fdopen'd asset, and with 0 there it
       mapped stdin, so no stored asset (missing.png included) ever loaded and the game retried for ever */
    st16(p + 14, (uint16_t)fileno(f));
    return p;
}
static const char *gpath(uint32_t va, char *buf, size_t n)
{
    const char *p = S(va);
    if (!p) return NULL;
    /* getcwd() says "/data/data/app", and a game that joins it to a host path it got from Java with the leading '/'
       dropped (Football Heroes' "/data/data/app/private/var/mobile/.../cache/x.db") means that host path */
    if (!strncmp(p, "/data/data/", 11)) {
        const char *h = strstr(p, "/private/var/");
        if (!h) h = strstr(p, "/var/mobile/");
        if (h) {
            /* that file, or a new one in that folder; otherwise the usual mapping */
            char dir[1100]; snprintf(dir, sizeof(dir), "%s", h);
            char *slash = strrchr(dir, '/'); if (slash && slash != dir) *slash = 0;
            if (access(h, F_OK) == 0 || access(dir, F_OK) == 0) { snprintf(buf, n, "%s", h); return buf; }
        }
    }
    return tl_path_resolve(p, buf, n);
}
/* The first opens that fail, with the path the game asked for and where it went: a game that waits on a missing file
 * says which one. */
static void log_open_fail(const char *what, uint32_t va, const char *host_path, int err)
{
    static atomic_int n;
    if (atomic_fetch_add(&n, 1) >= 60) return;
    tl_log_line("a32: %s \"%s\" failed (%s)%s%s", what, S(va) ? S(va) : "?", strerror(err),
                host_path && S(va) && strcmp(host_path, S(va)) ? " -> " : "",
                host_path && S(va) && strcmp(host_path, S(va)) ? host_path : "");
}
static void x_fopen(a32dyn_cpu *c, void *d)
{
    char b[1100];
    const char *p = gpath(c->r[0], b, sizeof(b)), *m = S(c->r[1]);
    FILE *f = p && m ? fopen(p, m) : NULL;
    if (!f) { int e = p ? errno : ENOENT; log_open_fail("fopen", c->r[0], p, e); set_errno(e); c->r[0] = 0; return; }
    c->r[0] = guest_file(f);
}
static void x_fdopen(a32dyn_cpu *c, void *d)
{
    const char *m = S(c->r[1]);
    FILE *f = m ? fdopen((int)c->r[0], m) : NULL;
    c->r[0] = f ? guest_file(f) : 0;
}
static void x_tmpfile(a32dyn_cpu *c, void *d) { c->r[0] = guest_file(tmpfile()); }
static void x_fclose(a32dyn_cpu *c, void *d)
{
    uint32_t fp = c->r[0];
    if (std_stream(fp) >= 0) { c->r[0] = 0; return; }
    FILE *f = host_file(fp);
    if (!f) { c->r[0] = (uint32_t)-1; return; }
    pthread_mutex_lock(&g_files_lk);
    g_files[ld32(fp + 4)] = NULL;
    pthread_mutex_unlock(&g_files_lk);
    st32(fp, 0);
    a32x_free(fp);
    c->r[0] = (uint32_t)fclose(f);
}
static void x_fread(a32dyn_cpu *c, void *d)
{
    FILE *f = host_file(c->r[3]);
    uint8_t *p = H(c->r[0]);
    c->r[0] = f && p && c->r[1] ? (uint32_t)fread(p, c->r[1], c->r[2], f) : 0;
}
static void write_stream(uint32_t fp, const void *buf, size_t n)
{
    char tmp[1024];
    size_t k = n < sizeof(tmp) - 1 ? n : sizeof(tmp) - 1;
    memcpy(tmp, buf, k); tmp[k] = 0;
    guest_log(std_stream(fp) == 2 ? "stderr" : "stdout", tmp);
}
static void x_fwrite(a32dyn_cpu *c, void *d)
{
    uint8_t *p = H(c->r[0]);
    uint32_t fp = c->r[3];
    if (!p || !c->r[1]) { c->r[0] = 0; return; }
    if (std_stream(fp) > 0) { write_stream(fp, p, (size_t)c->r[1] * c->r[2]); return; }
    FILE *f = host_file(fp);
    c->r[0] = f ? (uint32_t)fwrite(p, c->r[1], c->r[2], f) : 0;
}
static void x_fputs(a32dyn_cpu *c, void *d)
{
    const char *s = S(c->r[0]);
    uint32_t fp = c->r[1];
    if (!s) { c->r[0] = (uint32_t)-1; return; }
    if (std_stream(fp) > 0) { write_stream(fp, s, strlen(s)); c->r[0] = 1; return; }
    FILE *f = host_file(fp);
    c->r[0] = f ? (uint32_t)fputs(s, f) : (uint32_t)-1;
}
static void x_fputc(a32dyn_cpu *c, void *d)
{
    FILE *f = host_file(c->r[1]);
    if (f) c->r[0] = (uint32_t)fputc((int)c->r[0], f);
}
static void x_fgetc(a32dyn_cpu *c, void *d) { FILE *f = host_file(c->r[0]); c->r[0] = f ? (uint32_t)fgetc(f) : (uint32_t)-1; }
static void x_ungetc(a32dyn_cpu *c, void *d) { FILE *f = host_file(c->r[1]); c->r[0] = f ? (uint32_t)ungetc((int)c->r[0], f) : (uint32_t)-1; }
static void x_fgets(a32dyn_cpu *c, void *d)
{
    FILE *f = host_file(c->r[2]);
    char *p = (char *)H(c->r[0]);
    c->r[0] = f && p && fgets(p, (int)c->r[1], f) ? c->r[0] : 0;
}
static void x_fseek(a32dyn_cpu *c, void *d) { FILE *f = host_file(c->r[0]); c->r[0] = f ? (uint32_t)fseeko(f, (int32_t)c->r[1], (int)c->r[2]) : (uint32_t)-1; }
static void x_ftell(a32dyn_cpu *c, void *d) { FILE *f = host_file(c->r[0]); c->r[0] = f ? (uint32_t)(int32_t)ftello(f) : (uint32_t)-1; }
static void x_rewind(a32dyn_cpu *c, void *d) { FILE *f = host_file(c->r[0]); if (f) rewind(f); }
static void x_fflush(a32dyn_cpu *c, void *d) { FILE *f = host_file(c->r[0]); c->r[0] = f ? (uint32_t)fflush(f) : 0; }
static void x_feof(a32dyn_cpu *c, void *d) { FILE *f = host_file(c->r[0]); c->r[0] = f ? (uint32_t)(feof(f) != 0) : 1; }
static void x_ferror(a32dyn_cpu *c, void *d) { FILE *f = host_file(c->r[0]); c->r[0] = f ? (uint32_t)(ferror(f) != 0) : 0; }
static void x_clearerr(a32dyn_cpu *c, void *d) { FILE *f = host_file(c->r[0]); if (f) clearerr(f); }
static void x_fileno(a32dyn_cpu *c, void *d)
{
    int sn = std_stream(c->r[0]);
    if (sn >= 0) { c->r[0] = (uint32_t)sn; return; }
    FILE *f = host_file(c->r[0]);
    c->r[0] = f ? (uint32_t)fileno(f) : (uint32_t)-1;
}
static void x_setvbuf(a32dyn_cpu *c, void *d) { c->r[0] = 0; }
static void x_fprintf(a32dyn_cpu *c, void *d)
{
    a32x_args a; a32x_args_regs(&a, c, 2);
    sbuf s = { 0 };
    a32_format(&s, S(c->r[1]), &a);
    uint32_t fp = c->r[0];
    if (std_stream(fp) > 0) guest_log(std_stream(fp) == 2 ? "stderr" : "stdout", s.b);
    else { FILE *f = host_file(fp); if (f && s.b) fputs(s.b, f); }
    c->r[0] = (uint32_t)s.n;
    free(s.b);
}
static void x_vfprintf(a32dyn_cpu *c, void *d)
{
    a32x_args a; a32x_args_va(&a, c->r[2]);
    sbuf s = { 0 };
    a32_format(&s, S(c->r[1]), &a);
    uint32_t fp = c->r[0];
    if (std_stream(fp) > 0) guest_log(std_stream(fp) == 2 ? "stderr" : "stdout", s.b);
    else { FILE *f = host_file(fp); if (f && s.b) fputs(s.b, f); }
    c->r[0] = (uint32_t)s.n;
    free(s.b);
}
static void x_fscanf(a32dyn_cpu *c, void *d)
{
    /* the rest of the stream's line, scanned: enough for config files read with fscanf */
    FILE *f = host_file(c->r[0]);
    char line[2048];
    if (!f || !fgets(line, sizeof(line), f)) { c->r[0] = (uint32_t)-1; return; }
    a32x_args a; a32x_args_regs(&a, c, 2);
    c->r[0] = (uint32_t)a32_scan(line, S(c->r[1]), &a);
}

/* ------------------------------------------------------------------ files and directories */

static int host_open_flags(uint32_t lf)
{
    int f = (int)(lf & 3);
    if (lf & 0x40) f |= O_CREAT;
    if (lf & 0x80) f |= O_EXCL;
    if (lf & 0x200) f |= O_TRUNC;
    if (lf & 0x400) f |= O_APPEND;
    if (lf & 0x800) f |= O_NONBLOCK;
    if (lf & 0x4000) f |= O_DIRECTORY;
    if (lf & 0x80000) f |= O_CLOEXEC;
    return f;
}
static uint32_t linux_open_flags(int hf)
{
    uint32_t f = (uint32_t)(hf & 3);
    if (hf & O_APPEND) f |= 0x400;
    if (hf & O_NONBLOCK) f |= 0x800;
    return f;
}
static void x_open(a32dyn_cpu *c, void *d)
{
    char b[1100];
    const char *p = gpath(c->r[0], b, sizeof(b));
    int fd = p ? open(p, host_open_flags(c->r[1]), (int)(c->r[2] & 0777)) : -1;
    if (fd < 0) log_open_fail("open", c->r[0], p, p ? errno : ENOENT);
    c->r[0] = ret_errno(fd);
}
static void x_lseek(a32dyn_cpu *c, void *d) { c->r[0] = ret_errno((long)lseek((int)c->r[0], (int32_t)c->r[1], (int)c->r[2])); }
static void x_lseek64(a32dyn_cpu *c, void *d)
{
    /* off64_t in r2:r3, whence on the stack */
    int64_t off = (int64_t)(((uint64_t)c->r[3] << 32) | c->r[2]);
    off_t r = lseek((int)c->r[0], off, (int)ARG(c, 4));
    if (r < 0) set_errno(errno);
    R64(c, (uint64_t)r);
}
static void x_pread(a32dyn_cpu *c, void *d)
{
    uint8_t *p = H(c->r[1]);
    c->r[0] = p ? ret_errno((long)pread((int)c->r[0], p, c->r[2], (int32_t)c->r[3])) : (uint32_t)-1;
}
static void x_fsync(a32dyn_cpu *c, void *d) { c->r[0] = ret_errno(fsync((int)c->r[0])); }
static void x_dup(a32dyn_cpu *c, void *d) { c->r[0] = ret_errno(dup((int)c->r[0])); }
static void x_unlink(a32dyn_cpu *c, void *d) { char b[1100]; const char *p = gpath(c->r[0], b, sizeof(b)); c->r[0] = p ? ret_errno(unlink(p)) : (uint32_t)-1; }
static void x_rmdir(a32dyn_cpu *c, void *d) { char b[1100]; const char *p = gpath(c->r[0], b, sizeof(b)); c->r[0] = p ? ret_errno(rmdir(p)) : (uint32_t)-1; }
static void x_remove(a32dyn_cpu *c, void *d) { char b[1100]; const char *p = gpath(c->r[0], b, sizeof(b)); c->r[0] = p ? ret_errno(remove(p)) : (uint32_t)-1; }
static void x_mkdir(a32dyn_cpu *c, void *d) { char b[1100]; const char *p = gpath(c->r[0], b, sizeof(b)); c->r[0] = p ? ret_errno(mkdir(p, (mode_t)(c->r[1] & 0777))) : (uint32_t)-1; }
static void x_access(a32dyn_cpu *c, void *d) { char b[1100]; const char *p = gpath(c->r[0], b, sizeof(b)); c->r[0] = p ? ret_errno(access(p, (int)c->r[1])) : (uint32_t)-1; }
static void x_chdir(a32dyn_cpu *c, void *d) { char b[1100]; const char *p = gpath(c->r[0], b, sizeof(b)); c->r[0] = p ? ret_errno(chdir(p)) : (uint32_t)-1; }
static void x_rename(a32dyn_cpu *c, void *d)
{
    char b1[1100], b2[1100];
    const char *p = gpath(c->r[0], b1, sizeof(b1)), *q = gpath(c->r[1], b2, sizeof(b2));
    c->r[0] = p && q ? ret_errno(rename(p, q)) : (uint32_t)-1;
}
static void x_getcwd(a32dyn_cpu *c, void *d)
{
    /* the app's folder, under its Android name */
    const char *cwd = "/data/data/app";
    char *p = (char *)H(c->r[0]);
    if (!p) { c->r[0] = gstrdup(cwd); return; }
    if (c->r[1] <= strlen(cwd)) { c->r[0] = 0; return; }
    strcpy(p, cwd);
}
/* bionic's 32-bit ARM struct stat (the stat64 layout), 104 bytes */
static void put_stat(uint32_t va, const struct stat *st)
{
    uint8_t *p = H(va);
    if (!p) return;
    memset(p, 0, 104);
    uint64_t dev = (uint64_t)st->st_dev, ino = (uint64_t)st->st_ino, size = (uint64_t)st->st_size, blocks = (uint64_t)st->st_blocks;
    uint32_t v;
    memcpy(p + 0, &dev, 8);
    v = (uint32_t)ino; memcpy(p + 12, &v, 4);
    v = (uint32_t)st->st_mode; memcpy(p + 16, &v, 4);
    v = (uint32_t)st->st_nlink; memcpy(p + 20, &v, 4);
    v = (uint32_t)st->st_uid; memcpy(p + 24, &v, 4);
    v = (uint32_t)st->st_gid; memcpy(p + 28, &v, 4);
    memcpy(p + 48, &size, 8);
    v = (uint32_t)st->st_blksize; memcpy(p + 56, &v, 4);
    memcpy(p + 64, &blocks, 8);
    v = (uint32_t)st->st_atimespec.tv_sec; memcpy(p + 72, &v, 4);
    v = (uint32_t)st->st_mtimespec.tv_sec; memcpy(p + 80, &v, 4);
    v = (uint32_t)st->st_ctimespec.tv_sec; memcpy(p + 88, &v, 4);
    memcpy(p + 96, &ino, 8);
}
static void x_stat(a32dyn_cpu *c, void *d)
{
    char b[1100]; struct stat st;
    const char *p = gpath(c->r[0], b, sizeof(b));
    int r = p ? stat(p, &st) : -1;
    if (r == 0) put_stat(c->r[1], &st);
    c->r[0] = ret_errno(r);
}
static void x_lstat(a32dyn_cpu *c, void *d)
{
    char b[1100]; struct stat st;
    const char *p = gpath(c->r[0], b, sizeof(b));
    int r = p ? lstat(p, &st) : -1;
    if (r == 0) put_stat(c->r[1], &st);
    c->r[0] = ret_errno(r);
}
static void x_fstat(a32dyn_cpu *c, void *d)
{
    struct stat st;
    int r = fstat((int)c->r[0], &st);
    if (r == 0) put_stat(c->r[1], &st);
    c->r[0] = ret_errno(r);
}
/* a directory stream: a guest block holding the host DIR and a struct dirent (u64 ino, s64 off, u16 reclen, u8 type, name[256]) */
static void x_opendir(a32dyn_cpu *c, void *d)
{
    char b[1100];
    const char *p = gpath(c->r[0], b, sizeof(b));
    DIR *dir = p ? opendir(p) : NULL;
    if (!dir) { set_errno(errno); c->r[0] = 0; return; }
    uint32_t g = a32x_malloc(8 + 280);
    if (!g) { closedir(dir); c->r[0] = 0; return; }
    st32(g, 0xD1D1D1D1u);
    st32(g + 4, tl_a32_intern_host(dir));
    c->r[0] = g;
}
static void x_readdir(a32dyn_cpu *c, void *d)
{
    uint32_t g = c->r[0];
    DIR *dir = g && ld32(g) == 0xD1D1D1D1u ? tl_a32_hostptr(ld32(g + 4)) : NULL;
    struct dirent *e = dir ? readdir(dir) : NULL;
    if (!e) { c->r[0] = 0; return; }
    uint8_t *p = H(g + 8);
    memset(p, 0, 280);
    uint64_t ino = (uint64_t)e->d_ino;
    memcpy(p, &ino, 8);
    uint16_t rl = 280; memcpy(p + 16, &rl, 2);
    p[18] = e->d_type;
    snprintf((char *)p + 19, 256, "%s", e->d_name);
    c->r[0] = g + 8;
}
static void x_closedir(a32dyn_cpu *c, void *d)
{
    uint32_t g = c->r[0];
    DIR *dir = g && ld32(g) == 0xD1D1D1D1u ? tl_a32_hostptr(ld32(g + 4)) : NULL;
    if (dir) closedir(dir);
    if (g) { st32(g, 0); a32x_free(g); }
    c->r[0] = 0;
}
/* mmap/munmap/mremap: memory in the guest, a file's bytes read into it (a game maps its data files read-only).
 *
 * Every mapping is recorded (address, length, file or anonymous). munmap frees one only when it is unmapped whole: Android
 * keeps the rest of a partly unmapped mapping, and freeing the whole block then let the heap hand out memory the game was
 * still reading. A mapping given back is filled with 0xa5 and waits in a queue (up to 64 MiB) before its memory is used
 * again, so a read after munmap shows as 0xa5a5a5a5 instead of another object's data (Score!'s font crash called through
 * a vtable that held text).
 *  - file mappings come from the heap (Score! maps each stored asset and unmaps it after loading; page-aligned memory
 *    from the loader is never given back, so the 256 MiB would run out) and go back to it;
 *  - anonymous ones stay page-aligned (an allocator may count on that) and are reused for anonymous mappings of the same size;
 *  - MAP_FIXED at an address inside guest memory fills that place, as the game asked, instead of mapping somewhere else;
 *  - mremap moves a recorded mapping and gives back the old one; shrinking one shortens its record. */
#define MAX_FMAPS 4096
static struct { uint32_t va, len; uint8_t anon; } g_mmaps[MAX_FMAPS];
static pthread_mutex_t g_fmaps_lk = PTHREAD_MUTEX_INITIALIZER;
#define FMAP_QUAR 512
static struct { uint32_t va, len; uint8_t anon; } g_quar[FMAP_QUAR];
static uint32_t g_quar_head, g_quar_n, g_quar_bytes;
#define ANON_POOL 256
static struct { uint32_t va, len; } g_anon_pool[ANON_POOL];
static uint32_t g_anon_pool_n;

static void map_note(uint32_t va, uint32_t len, bool anon)
{
    pthread_mutex_lock(&g_fmaps_lk);
    for (int i = 0; i < MAX_FMAPS; i++) if (!g_mmaps[i].va) { g_mmaps[i].va = va; g_mmaps[i].len = len; g_mmaps[i].anon = anon; break; }
    pthread_mutex_unlock(&g_fmaps_lk);
}
/* va..va+len unmaps a recorded mapping whole: forget it, and give its length and kind (0: not one, or only part of one) */
static uint32_t map_take(uint32_t va, uint32_t len, bool *anon)
{
    uint32_t got = 0;
    pthread_mutex_lock(&g_fmaps_lk);
    for (int i = 0; va && i < MAX_FMAPS; i++) {
        uint32_t b = g_mmaps[i].va, n = g_mmaps[i].len;
        if (!b || va < b || va >= b + n) continue;
        /* whole, or all but the last partial page: Score! unmaps its asset mappings with the length rounded down to whole pages
         * (20480 of a 21431-byte mapping), which on Android leaves one page mapped and here kept the whole block */
        if (va == b && (len >= n || n - len < 4096u)) { got = n; *anon = g_mmaps[i].anon; g_mmaps[i].va = 0; }
        else {
            static atomic_int said;
            if (atomic_fetch_add(&said, 1) < 8)
                tl_log_line("a32: munmap(0x%x, %u) is part of the mapping 0x%x (%u bytes): kept", va, len, b, n);
        }
        break;
    }
    pthread_mutex_unlock(&g_fmaps_lk);
    return got;
}
static bool map_shrink(uint32_t va, uint32_t len)   /* mremap to a smaller size: the record ends there */
{
    bool ours = false;
    pthread_mutex_lock(&g_fmaps_lk);
    for (int i = 0; va && i < MAX_FMAPS; i++) if (g_mmaps[i].va == va) { if (len < g_mmaps[i].len) g_mmaps[i].len = len; ours = true; break; }
    pthread_mutex_unlock(&g_fmaps_lk);
    return ours;
}
/* A mapping given back: poisoned, queued, and the oldest in the queue really freed (heap) or pooled (anonymous) */
static void map_release(uint32_t va, uint32_t n, bool anon)
{
    memset(H(va), 0xa5, n);
    struct { uint32_t va, len; uint8_t anon; } drop[FMAP_QUAR];
    int nd = 0;
    pthread_mutex_lock(&g_fmaps_lk);
    while (g_quar_n && (g_quar_n == FMAP_QUAR || g_quar_bytes + n > (64u << 20))) {
        uint32_t k = (g_quar_head + FMAP_QUAR - g_quar_n) % FMAP_QUAR;
        drop[nd].va = g_quar[k].va; drop[nd].len = g_quar[k].len; drop[nd].anon = g_quar[k].anon; nd++;
        g_quar_bytes -= g_quar[k].len; g_quar_n--;
    }
    g_quar[g_quar_head].va = va; g_quar[g_quar_head].len = n; g_quar[g_quar_head].anon = anon;
    g_quar_head = (g_quar_head + 1) % FMAP_QUAR; g_quar_n++; g_quar_bytes += n;
    for (int i = 0; i < nd; i++)
        if (drop[i].anon && g_anon_pool_n < ANON_POOL) { g_anon_pool[g_anon_pool_n].va = drop[i].va; g_anon_pool[g_anon_pool_n].len = drop[i].len; g_anon_pool_n++; }
    pthread_mutex_unlock(&g_fmaps_lk);
    for (int i = 0; i < nd; i++) if (!drop[i].anon) a32x_free(drop[i].va);
}
static uint32_t anon_get(uint32_t size)   /* page-aligned zeroed memory: a pooled block of this size, or new */
{
    uint32_t p = 0;
    pthread_mutex_lock(&g_fmaps_lk);
    for (uint32_t i = 0; i < g_anon_pool_n; i++)
        if (g_anon_pool[i].len == size) { p = g_anon_pool[i].va; g_anon_pool[i] = g_anon_pool[--g_anon_pool_n]; break; }
    pthread_mutex_unlock(&g_fmaps_lk);
    if (!p) p = aligned_alloc32(4096, size);
    if (p) memset(H(p), 0, size);
    return p;
}
static void x_mmap(a32dyn_cpu *c, void *d)
{
    uint32_t addr = c->r[0], len = c->r[1], flags = c->r[3];
    int fd = (int)ARG(c, 4);
    uint32_t off = ARG(c, 5);
    bool file = !(flags & 0x20) && fd >= 0;
    if (!len) { set_errno(EINVAL); c->r[0] = (uint32_t)-1; return; }
    uint32_t p;
    if ((flags & 0x10) && addr && H(addr) && H(addr + len - 1)) {        /* MAP_FIXED inside guest memory: that place */
        p = addr;
        memset(H(p), 0, len);
    } else if (file) {
        p = a32x_malloc(len);
        if (p) { memset(H(p), 0, len); map_note(p, len, false); }
    } else {
        uint32_t size = (len + 4095u) & ~4095u;
        p = anon_get(size);
        if (p) map_note(p, size, true);
    }
    if (!p) { set_errno(ENOMEM); c->r[0] = (uint32_t)-1; return; }
    if (file) {
        ssize_t r = pread(fd, H(p), len, (off_t)off);
        if (r < 0) {
            static atomic_int said;
            if (atomic_fetch_add(&said, 1) < 8) tl_log_line("a32: mmap of fd %d at %u (%u bytes): read failed (%s)", fd, off, len, strerror(errno));
        }
    }
    c->r[0] = p;
}
static void x_munmap(a32dyn_cpu *c, void *d)
{
    uint32_t va = c->r[0], len = (c->r[1] + 4095u) & ~4095u;
    bool anon = false;
    uint32_t n = map_take(va, len < c->r[1] ? c->r[1] : len, &anon);
    c->r[0] = 0;
    if (n) map_release(va, n, anon);
}

/* ------------------------------------------------------------------ math (soft-float: floats in r0.., doubles in r0:r1, r2:r3) */

#define F1(nm, fn) static void x_##nm(a32dyn_cpu *c, void *d) { c->r[0] = FB(fn(F(c->r[0]))); }
#define F2(nm, fn) static void x_##nm(a32dyn_cpu *c, void *d) { c->r[0] = FB(fn(F(c->r[0]), F(c->r[1]))); }
#define D1(nm, fn) static void x_##nm(a32dyn_cpu *c, void *d) { RD(c, fn(D(c->r[0], c->r[1]))); }
#define D2(nm, fn) static void x_##nm(a32dyn_cpu *c, void *d) { RD(c, fn(D(c->r[0], c->r[1]), D(c->r[2], c->r[3]))); }
F1(sinf, sinf) F1(cosf, cosf) F1(tanf, tanf) F1(asinf, asinf) F1(acosf, acosf) F1(atanf, atanf) F1(sqrtf, sqrtf)
F1(expf, expf) F1(logf, logf) F1(log10f, log10f) F1(floorf, floorf) F1(ceilf, ceilf) F1(fabsf, fabsf) F1(roundf, roundf)
F1(sinhf, sinhf) F1(coshf, coshf) F1(tanhf, tanhf) F1(exp2f, exp2f) F1(log2f, log2f) F1(truncf, truncf)
F2(atan2f, atan2f) F2(powf, powf) F2(fmodf, fmodf) F2(hypotf, hypotf) F2(fminf, fminf) F2(fmaxf, fmaxf)
D1(sin, sin) D1(cos, cos) D1(tan, tan) D1(asin, asin) D1(acos, acos) D1(atan, atan) D1(sqrt, sqrt) D1(exp, exp)
D1(log, log) D1(log10, log10) D1(floor, floor) D1(ceil, ceil) D1(fabs, fabs) D1(round, round) D1(sinh, sinh)
D1(cosh, cosh) D1(tanh, tanh) D1(exp2, exp2) D1(log2, log2) D1(trunc, trunc)
D2(atan2, atan2) D2(pow, pow) D2(fmod, fmod) D2(hypot, hypot) D2(fmin, fmin) D2(fmax, fmax)
static void x_lroundf(a32dyn_cpu *c, void *d) { c->r[0] = (uint32_t)(int32_t)lroundf(F(c->r[0])); }
static void x_lrintf(a32dyn_cpu *c, void *d) { c->r[0] = (uint32_t)(int32_t)lrintf(F(c->r[0])); }
static void x_ldexpf(a32dyn_cpu *c, void *d) { c->r[0] = FB(ldexpf(F(c->r[0]), (int)c->r[1])); }
static void x_ldexp(a32dyn_cpu *c, void *d) { RD(c, ldexp(D(c->r[0], c->r[1]), (int)c->r[2])); }
static void x_frexpf(a32dyn_cpu *c, void *d) { int e = 0; float v = frexpf(F(c->r[0]), &e); st32(c->r[1], (uint32_t)e); c->r[0] = FB(v); }
static void x_frexp(a32dyn_cpu *c, void *d) { int e = 0; double v = frexp(D(c->r[0], c->r[1]), &e); st32(c->r[2], (uint32_t)e); RD(c, v); }
static void x_modff(a32dyn_cpu *c, void *d) { float ip = 0; float v = modff(F(c->r[0]), &ip); st32(c->r[1], FB(ip)); c->r[0] = FB(v); }
static void x_modf(a32dyn_cpu *c, void *d)
{
    double ip = 0; double v = modf(D(c->r[0], c->r[1]), &ip);
    uint64_t b; memcpy(&b, &ip, 8); st64(c->r[2], b);
    RD(c, v);
}
static void x_rand(a32dyn_cpu *c, void *d) { c->r[0] = (uint32_t)(rand() & 0x7fffffff); }
static void x_srand(a32dyn_cpu *c, void *d) { srand(c->r[0]); }
static void x_lrand48(a32dyn_cpu *c, void *d) { c->r[0] = (uint32_t)lrand48(); }
static void x_srand48(a32dyn_cpu *c, void *d) { srand48((long)(int32_t)c->r[0]); }
static void x_drand48(a32dyn_cpu *c, void *d) { RD(c, drand48()); }

/* ------------------------------------------------------------------ time */

static void x_time(a32dyn_cpu *c, void *d)
{
    uint32_t t = (uint32_t)time(NULL);
    if (c->r[0]) st32(c->r[0], t);
    c->r[0] = t;
}
static void x_gettimeofday(a32dyn_cpu *c, void *d)
{
    struct timeval tv;
    gettimeofday(&tv, NULL);
    if (c->r[0]) { st32(c->r[0], (uint32_t)tv.tv_sec); st32(c->r[0] + 4, (uint32_t)tv.tv_usec); }
    c->r[0] = 0;
}
static void x_clock_gettime(a32dyn_cpu *c, void *d)
{
    /* Linux's clocks: 0 realtime, 1 monotonic, 4 monotonic raw, 7 boottime */
    clockid_t id = c->r[0] == 0 ? CLOCK_REALTIME : CLOCK_MONOTONIC;
    struct timespec ts;
    clock_gettime(id, &ts);
    st32(c->r[1], (uint32_t)ts.tv_sec);
    st32(c->r[1] + 4, (uint32_t)ts.tv_nsec);
    c->r[0] = 0;
}
static void x_clock(a32dyn_cpu *c, void *d) { c->r[0] = (uint32_t)clock(); }
/* struct tm: nine ints, then long tm_gmtoff and const char *tm_zone: 44 bytes */
static void put_tm(uint32_t va, const struct tm *t)
{
    uint8_t *p = H(va);
    if (!p || !t) return;
    int32_t v[11] = { t->tm_sec, t->tm_min, t->tm_hour, t->tm_mday, t->tm_mon, t->tm_year, t->tm_wday, t->tm_yday, t->tm_isdst, (int32_t)t->tm_gmtoff, 0 };
    memcpy(p, v, 44);
}
static void get_tm(uint32_t va, struct tm *t)
{
    memset(t, 0, sizeof(*t));
    uint8_t *p = H(va);
    if (!p) return;
    int32_t v[10]; memcpy(v, p, 40);
    t->tm_sec = v[0]; t->tm_min = v[1]; t->tm_hour = v[2]; t->tm_mday = v[3]; t->tm_mon = v[4];
    t->tm_year = v[5]; t->tm_wday = v[6]; t->tm_yday = v[7]; t->tm_isdst = v[8]; t->tm_gmtoff = v[9];
}
static _Thread_local uint32_t t_tm;
static uint32_t tm_buf(void) { if (!t_tm) t_tm = tl_a32_alloc(48); return t_tm; }
static void x_localtime(a32dyn_cpu *c, void *d) { time_t t = (time_t)(int32_t)ld32(c->r[0]); struct tm r; localtime_r(&t, &r); put_tm(tm_buf(), &r); c->r[0] = tm_buf(); }
static void x_gmtime(a32dyn_cpu *c, void *d) { time_t t = (time_t)(int32_t)ld32(c->r[0]); struct tm r; gmtime_r(&t, &r); put_tm(tm_buf(), &r); c->r[0] = tm_buf(); }
static void x_localtime_r(a32dyn_cpu *c, void *d) { time_t t = (time_t)(int32_t)ld32(c->r[0]); struct tm r; localtime_r(&t, &r); put_tm(c->r[1], &r); c->r[0] = c->r[1]; }
static void x_gmtime_r(a32dyn_cpu *c, void *d) { time_t t = (time_t)(int32_t)ld32(c->r[0]); struct tm r; gmtime_r(&t, &r); put_tm(c->r[1], &r); c->r[0] = c->r[1]; }
static _Thread_local uint32_t t_ctime;
static void x_ctime(a32dyn_cpu *c, void *d)   /* ctime(const time_t *): "Wed Jun 30 21:49:08 1993\n" in a buffer of its own */
{
    if (!t_ctime) t_ctime = tl_a32_alloc(32);
    time_t t = (time_t)(int32_t)ld32(c->r[0]); struct tm r; char buf[32];
    if (!t_ctime || !localtime_r(&t, &r) || !strftime(buf, sizeof(buf), "%a %b %e %H:%M:%S %Y\n", &r)) { c->r[0] = 0; return; }
    memcpy(H(t_ctime), buf, strlen(buf) + 1);
    c->r[0] = t_ctime;
}
static void x_mktime(a32dyn_cpu *c, void *d) { struct tm t; get_tm(c->r[0], &t); time_t r = mktime(&t); put_tm(c->r[0], &t); c->r[0] = (uint32_t)r; }
static void x_difftime(a32dyn_cpu *c, void *d) { RD(c, difftime((time_t)(int32_t)c->r[0], (time_t)(int32_t)c->r[1])); }
static void x_strftime(a32dyn_cpu *c, void *d)
{
    struct tm t; get_tm(c->r[3], &t);
    char *p = (char *)H(c->r[0]); const char *f = S(c->r[2]);
    c->r[0] = p && f ? (uint32_t)strftime(p, c->r[1], f, &t) : 0;
}
/* Sleeps: a long one is slept in slices, so a game being ended (tl_a32_quitting) is not waited for */
bool tl_a32_quitting(void);
static void q_sleep_us(uint64_t us)
{
    while (us) {
        uint64_t k = us > 50000 ? 50000 : us;
        if (us > 50000 && tl_a32_quitting()) return;
        usleep((useconds_t)k);
        us -= k;
    }
}
static void x_usleep(a32dyn_cpu *c, void *d) { q_sleep_us(c->r[0]); c->r[0] = 0; }
static void x_sleep(a32dyn_cpu *c, void *d) { q_sleep_us((uint64_t)c->r[0] * 1000000u); c->r[0] = 0; }
static void x_nanosleep(a32dyn_cpu *c, void *d)
{
    struct timespec ts = { (time_t)(int32_t)ld32(c->r[0]), (long)(int32_t)ld32(c->r[0] + 4) };
    if (ts.tv_sec > 0) { q_sleep_us((uint64_t)ts.tv_sec * 1000000u + (uint64_t)ts.tv_nsec / 1000u); c->r[0] = 0; return; }
    c->r[0] = ret_errno(nanosleep(&ts, NULL));
}

/* ------------------------------------------------------------------ threads: mutexes, conditions, semaphores, keys */

/* A guest mutex, condition or semaphore is one 32-bit word: zero (or a static initializer) until first used, then
 * 0x80000000 | the index of the host object made for it. */
#define HOBJ_MAX 65536
static void *g_hobj[HOBJ_MAX];
static uint8_t g_hkind[HOBJ_MAX];        /* 1 mutex, 2 condition, 3 semaphore: what a32x_quit_wake wakes */
static atomic_uint g_nhobj = 1;
static pthread_mutex_t g_make_lk = PTHREAD_MUTEX_INITIALIZER;
typedef struct { pthread_mutex_t m; pthread_cond_t cv; uint32_t count; } hsem;

static void *new_mutex(uint32_t word);
static void *new_cond(uint32_t word);
static void *new_sem(uint32_t word);
static void *made(uint32_t va) { uint32_t v = ld32(va); return (v & 0x80000000u) && (v & 0x7fffffffu) < HOBJ_MAX ? g_hobj[v & 0x7fffffffu] : NULL; }
static void *make(uint32_t va, void *(*ctor)(uint32_t word))
{
    if (!H(va)) return NULL;
    void *o = made(va);
    if (o) return o;
    pthread_mutex_lock(&g_make_lk);
    o = made(va);
    if (!o) {
        uint32_t i = atomic_fetch_add(&g_nhobj, 1);
        if (i < HOBJ_MAX) {
            o = ctor(ld32(va));
            g_hobj[i] = o;
            g_hkind[i] = ctor == new_mutex ? 1 : ctor == new_cond ? 2 : ctor == new_sem ? 3 : 0;
            st32(va, 0x80000000u | i);
        } else tl_log_line("a32: more than %d guest mutexes", HOBJ_MAX);
    }
    pthread_mutex_unlock(&g_make_lk);
    return o;
}
/* A guest mutex: the host mutex (first, so it is also a pthread_mutex_t *) and which thread holds it how deep. A game being
 * ended has its threads leave guest code wherever they are, some holding mutexes; each gives back what it holds as it goes
 * (a32x_release_held), or another thread blocked on one would wait for good. */
typedef struct { pthread_mutex_t m; _Atomic uint32_t owner; uint32_t depth; } gmutex;
static _Thread_local uint32_t t_mid;
static uint32_t my_mid(void) { if (!t_mid) { static atomic_uint n = 1; t_mid = atomic_fetch_add(&n, 1); } return t_mid; }
static void gm_took(gmutex *g) { uint32_t me = my_mid(); if (atomic_load(&g->owner) == me) g->depth++; else { atomic_store(&g->owner, me); g->depth = 1; } }
static void gm_gives(gmutex *g) { if (atomic_load(&g->owner) == my_mid() && g->depth && !--g->depth) atomic_store(&g->owner, 0); }
static void *new_mutex(uint32_t word)
{
    gmutex *gm = calloc(1, sizeof(*gm));
    pthread_mutex_t *m = gm ? &gm->m : NULL;
    if (!m) return NULL;
    pthread_mutexattr_t a;
    pthread_mutexattr_init(&a);
    /* bionic's static initializers: 0 normal, 0x4000 recursive, 0x8000 error-checking; pthread_mutex_init passes the type with 0x10000 */
    if (word == 0x4000 || word == 0x10001) pthread_mutexattr_settype(&a, PTHREAD_MUTEX_RECURSIVE);
    else if (word == 0x8000 || word == 0x10002) pthread_mutexattr_settype(&a, PTHREAD_MUTEX_ERRORCHECK);
    pthread_mutex_init(m, &a);
    pthread_mutexattr_destroy(&a);
    return m;
}
static void *new_cond(uint32_t word) { pthread_cond_t *cv = calloc(1, sizeof(*cv)); pthread_cond_init(cv, NULL); return cv; }
static void *new_sem(uint32_t word)
{
    hsem *s = calloc(1, sizeof(*s));
    pthread_mutex_init(&s->m, NULL);
    pthread_cond_init(&s->cv, NULL);
    s->count = word & 0x7fffffffu;
    return s;
}
static void x_mutexattr_init(a32dyn_cpu *c, void *d) { st32(c->r[0], 0); c->r[0] = 0; }
static void x_mutexattr_settype(a32dyn_cpu *c, void *d) { st32(c->r[0], c->r[1]); c->r[0] = 0; }
static void x_mutexattr_gettype(a32dyn_cpu *c, void *d) { st32(c->r[1], ld32(c->r[0])); c->r[0] = 0; }
static void x_mutex_init(a32dyn_cpu *c, void *d)
{
    uint32_t type = c->r[1] ? ld32(c->r[1]) & 3 : 0;
    st32(c->r[0], type ? 0x10000u | type : 0);
    make(c->r[0], new_mutex);
    c->r[0] = 0;
}
static void x_mutex_lock(a32dyn_cpu *c, void *d)
{
    gmutex *g = make(c->r[0], new_mutex);
    int r = g ? pthread_mutex_lock(&g->m) : 0;
    if (g && !r) gm_took(g);
    c->r[0] = (uint32_t)r;
}
static void x_mutex_unlock(a32dyn_cpu *c, void *d)
{
    gmutex *g = make(c->r[0], new_mutex);
    if (g) gm_gives(g);
    c->r[0] = g ? (uint32_t)pthread_mutex_unlock(&g->m) : 0;
}
static void x_mutex_trylock(a32dyn_cpu *c, void *d)
{
    gmutex *g = make(c->r[0], new_mutex);
    int r = g ? pthread_mutex_trylock(&g->m) : 0;
    if (g && !r) gm_took(g);
    c->r[0] = r == EBUSY ? 16 : (uint32_t)r;
}
static void x_cond_init(a32dyn_cpu *c, void *d) { st32(c->r[0], 0); make(c->r[0], new_cond); c->r[0] = 0; }
static void x_cond_signal(a32dyn_cpu *c, void *d) { pthread_cond_t *cv = make(c->r[0], new_cond); c->r[0] = cv ? (uint32_t)pthread_cond_signal(cv) : 0; }
static void x_cond_broadcast(a32dyn_cpu *c, void *d) { pthread_cond_t *cv = make(c->r[0], new_cond); c->r[0] = cv ? (uint32_t)pthread_cond_broadcast(cv) : 0; }
/* while a thread waits, the mutex is not its own; it is again when the wait ends */
static uint32_t gm_lend(gmutex *g) { uint32_t dpt = g->depth; if (atomic_load(&g->owner) == my_mid()) { g->depth = 0; atomic_store(&g->owner, 0); } return dpt; }
static void gm_back(gmutex *g, uint32_t dpt) { atomic_store(&g->owner, my_mid()); g->depth = dpt ? dpt : 1; }
static void x_cond_wait(a32dyn_cpu *c, void *d)
{
    pthread_cond_t *cv = make(c->r[0], new_cond);
    gmutex *g = make(c->r[1], new_mutex);
    if (!cv || !g) { c->r[0] = 0; return; }
    uint32_t dpt = gm_lend(g);
    int r = pthread_cond_wait(cv, &g->m);
    gm_back(g, dpt);
    c->r[0] = (uint32_t)r;
}
static void x_cond_timedwait(a32dyn_cpu *c, void *d)
{
    pthread_cond_t *cv = make(c->r[0], new_cond);
    gmutex *g = make(c->r[1], new_mutex);
    struct timespec ts = { (time_t)(int32_t)ld32(c->r[2]), (long)(int32_t)ld32(c->r[2] + 4) };
    if (!cv || !g) { c->r[0] = 0; return; }
    uint32_t dpt = gm_lend(g);
    int r = pthread_cond_timedwait(cv, &g->m, &ts);
    gm_back(g, dpt);
    c->r[0] = r == ETIMEDOUT ? 110 : (uint32_t)r;
}
/* pthread_cond_timedwait_relative_np(cond, mutex, const timespec *relative): Bink's video threads wait with it */
static void x_cond_timedwait_rel(a32dyn_cpu *c, void *d)
{
    pthread_cond_t *cv = make(c->r[0], new_cond);
    gmutex *g = make(c->r[1], new_mutex);
    if (!cv || !g) { c->r[0] = 0; return; }
    struct timespec now, ts;
    clock_gettime(CLOCK_REALTIME, &now);
    long long ns = (long long)(int32_t)ld32(c->r[2] + 4), sec = (int32_t)ld32(c->r[2]);
    if (!c->r[2]) { sec = 0; ns = 0; }
    ts.tv_sec = now.tv_sec + (time_t)sec; ns += now.tv_nsec;
    ts.tv_sec += (time_t)(ns / 1000000000LL); ts.tv_nsec = (long)(ns % 1000000000LL);
    uint32_t dpt = gm_lend(g);
    int r = pthread_cond_timedwait(cv, &g->m, &ts);
    gm_back(g, dpt);
    c->r[0] = r == ETIMEDOUT ? 110 : (uint32_t)r;
}
static void x_sem_init(a32dyn_cpu *c, void *d) { st32(c->r[0], 0); hsem *s = make(c->r[0], new_sem); if (s) s->count = c->r[2]; c->r[0] = 0; }
static void x_sem_post(a32dyn_cpu *c, void *d)
{
    hsem *s = make(c->r[0], new_sem);
    if (s) { pthread_mutex_lock(&s->m); s->count++; pthread_cond_signal(&s->cv); pthread_mutex_unlock(&s->m); }
    c->r[0] = 0;
}
static void x_sem_wait(a32dyn_cpu *c, void *d)
{
    hsem *s = make(c->r[0], new_sem);
    if (s) {
        pthread_mutex_lock(&s->m);
        while (!s->count && !tl_a32_quitting()) pthread_cond_wait(&s->cv, &s->m);
        if (s->count) s->count--;
        pthread_mutex_unlock(&s->m);
    }
    c->r[0] = 0;
}
static void x_sem_trywait(a32dyn_cpu *c, void *d)
{
    hsem *s = make(c->r[0], new_sem);
    int ok = 0;
    if (s) { pthread_mutex_lock(&s->m); if (s->count) { s->count--; ok = 1; } pthread_mutex_unlock(&s->m); }
    if (!ok) st32(errno_va(), 11);
    c->r[0] = ok ? 0 : (uint32_t)-1;
}
static void x_sem_getvalue(a32dyn_cpu *c, void *d) { hsem *s = make(c->r[0], new_sem); st32(c->r[1], s ? s->count : 0); c->r[0] = 0; }
static void x_sem_destroy(a32dyn_cpu *c, void *d) { c->r[0] = 0; }

/* thread-specific data: keys are small numbers, each thread's values a table of its own */
#define NKEYS 256
static atomic_uint g_nkeys = 1;
static _Thread_local uint32_t t_keyval[NKEYS];
static void x_key_create(a32dyn_cpu *c, void *d)
{
    uint32_t k = atomic_fetch_add(&g_nkeys, 1);
    if (k >= NKEYS) { c->r[0] = 11; return; }
    st32(c->r[0], k);
    c->r[0] = 0;
}
static void x_getspecific(a32dyn_cpu *c, void *d) { c->r[0] = c->r[0] < NKEYS ? t_keyval[c->r[0]] : 0; }
static void x_setspecific(a32dyn_cpu *c, void *d) { if (c->r[0] < NKEYS) t_keyval[c->r[0]] = c->r[1]; c->r[0] = 0; }

/* threads: a guest pthread_t is a small number naming the host thread */
typedef struct { uint32_t pc, arg, ret, stack; pthread_t th; bool used, detached, done; } gthread;
static gthread g_threads[1024];
static pthread_mutex_t g_threads_lk = PTHREAD_MUTEX_INITIALIZER;
static _Thread_local uint32_t t_self;
static void *gthread_main(void *p)
{
    gthread *t = p;
    t_self = (uint32_t)(t - g_threads);
    { void tl_thread_altstack(void); tl_thread_altstack(); }   /* a fault that leaves this thread's stack unusable is still reported */
    tl_a32_thread_stack_size(t->stack);
    uint32_t r = (uint32_t)tl_a32_call(t->pc, t->arg, 0, 0, 0);
    if (t->ret == 0) t->ret = r;   /* pthread_exit may have set it */
    /* a detached thread's number is free once it ends (only join freed them: a game that starts a thread per request
       ran out after 1023) */
    pthread_mutex_lock(&g_threads_lk);
    t->done = true;
    if (t->detached) t->used = false;
    pthread_mutex_unlock(&g_threads_lk);
    return NULL;
}
static void x_pthread_create(a32dyn_cpu *c, void *d)
{
    pthread_mutex_lock(&g_threads_lk);
    uint32_t i;
    for (i = 1; i < 1024; i++) if (!g_threads[i].used) break;
    if (i < 1024) { g_threads[i].used = true; g_threads[i].pc = c->r[2]; g_threads[i].arg = c->r[3]; g_threads[i].ret = 0; g_threads[i].detached = g_threads[i].done = false; }
    if (i < 1024) g_threads[i].stack = c->r[1] ? ld32(c->r[1] + 8) : 0;   /* bionic's attr: stack_size at 8 */
    pthread_mutex_unlock(&g_threads_lk);
    if (i >= 1024) { c->r[0] = 11; return; }
    pthread_attr_t a;
    pthread_attr_init(&a);
    /* The host stack: guest code does not run on it (that has its own, in guest memory), but everything the guest calls
     * does, and a JNI call from here runs Java in the interpreter. With 1 MiB the interpreter had 640 KiB before it must
     * throw StackOverflowError, and Batman: Arkham Origins' callbacks into Java did (JavaCallback_HasOfferInit, 19 times
     * JavaCallback_AndroidIAPIsAmazonBuild). 8 MiB of address space; pages are used as touched. */
    pthread_attr_setstacksize(&a, 8u << 20);
    bool det = c->r[1] && (ld32(c->r[1]) & 1);   /* bionic's attr: flags at 0, PTHREAD_ATTR_FLAG_DETACHED is 1 */
    if (det) { g_threads[i].detached = true; pthread_attr_setdetachstate(&a, PTHREAD_CREATE_DETACHED); }
    int r = pthread_create(&g_threads[i].th, &a, gthread_main, &g_threads[i]);
    pthread_attr_destroy(&a);
    if (r) { g_threads[i].used = false; c->r[0] = 11; return; }
    st32(c->r[0], i);
    c->r[0] = 0;
}
static void x_pthread_join(a32dyn_cpu *c, void *d)
{
    uint32_t i = c->r[0];
    if (!i || i >= 1024 || !g_threads[i].used) { c->r[0] = 3; return; }
    pthread_join(g_threads[i].th, NULL);
    if (c->r[1]) st32(c->r[1], g_threads[i].ret);
    g_threads[i].used = false;
    c->r[0] = 0;
}
static void x_pthread_detach(a32dyn_cpu *c, void *d)
{
    uint32_t i = c->r[0];
    pthread_mutex_lock(&g_threads_lk);
    if (i && i < 1024 && g_threads[i].used && !g_threads[i].detached) {
        pthread_detach(g_threads[i].th);
        g_threads[i].detached = true;
        if (g_threads[i].done) g_threads[i].used = false;
    }
    pthread_mutex_unlock(&g_threads_lk);
    c->r[0] = 0;
}
static void x_pthread_self(a32dyn_cpu *c, void *d)
{
    if (!t_self) {
        /* a thread the guest did not start (Java's render thread): a number of its own */
        static atomic_uint next = 2048;
        t_self = atomic_fetch_add(&next, 1);
    }
    c->r[0] = t_self;
}
static void x_pthread_equal(a32dyn_cpu *c, void *d) { c->r[0] = c->r[0] == c->r[1]; }
/* pthread_exit(value): the thread's call into guest code ends here, as exit() ends one, and its start routine "returns"
 * value to pthread_join. It was a stub that returned 0 -- into code that does not expect pthread_exit to come back
 * (Score! imports it). */
static void x_pthread_exit(a32dyn_cpu *c, void *d)
{
    uint32_t v = c->r[0];
    if (t_self && t_self < 1024) g_threads[t_self].ret = v;
    c->r[0] = v;
    c->r[15] = tl_a32_sentinel();
}
/* ---- ending a game in this session (tl_a32_end_game in husk-tl-arm32.c) */
/* guest threads not yet ended */
int a32x_threads_alive(void)
{
    int n = 0;
    pthread_mutex_lock(&g_threads_lk);
    for (int i = 1; i < 1024; i++) if (g_threads[i].used && !g_threads[i].done) n++;
    pthread_mutex_unlock(&g_threads_lk);
    return n;
}
/* the calling thread leaves guest code for good: the guest mutexes it holds are given back */
void a32x_release_held(void)
{
    uint32_t me = t_mid, n = atomic_load(&g_nhobj);
    if (!me) return;
    for (uint32_t i = 1; i < n && i < HOBJ_MAX; i++) {
        if (g_hkind[i] != 1 || !g_hobj[i]) continue;
        gmutex *g = g_hobj[i];
        if (atomic_load(&g->owner) != me) continue;
        uint32_t dpt = g->depth ? g->depth : 1;
        g->depth = 0; atomic_store(&g->owner, 0);
        while (dpt--) pthread_mutex_unlock(&g->m);
    }
}
static void sl_quit_all(void);
/* every guest condition and semaphore wakes its waiters (they find the game ending at their next import), OpenSL players stop */
void a32x_quit_wake(void)
{
    uint32_t n = atomic_load(&g_nhobj);
    for (uint32_t i = 1; i < n && i < HOBJ_MAX; i++) {
        if (!g_hobj[i]) continue;
        if (g_hkind[i] == 2) pthread_cond_broadcast((pthread_cond_t *)g_hobj[i]);
        else if (g_hkind[i] == 3) { hsem *sm = g_hobj[i]; pthread_mutex_lock(&sm->m); pthread_cond_broadcast(&sm->cv); pthread_mutex_unlock(&sm->m); }
    }
    sl_quit_all();
}
/* pthread_attr_setdetachstate / getdetachstate: kept in the attr's flags word, as bionic does, for pthread_create */
static void x_attr_setdetach(a32dyn_cpu *c, void *d) { uint32_t f = ld32(c->r[0]); st32(c->r[0], c->r[1] == 1 ? f | 1u : f & ~1u); c->r[0] = 0; }
static void x_attr_getdetach(a32dyn_cpu *c, void *d) { if (c->r[1]) st32(c->r[1], ld32(c->r[0]) & 1u); c->r[0] = 0; }
/* pthread_attr_setstacksize / getstacksize: kept in the attr as bionic does (stack_size at 8), for x_pthread_create, which
 * gives a new thread a guest stack of that size (at least 1 MiB, at most 16). It was ignored: a thread asking for more than
 * 1 MiB ran off its stack into whatever lay below. */
static void x_attr_setstacksize(a32dyn_cpu *c, void *d) { if (c->r[0]) st32(c->r[0] + 8, c->r[1]); c->r[0] = 0; }
static void x_attr_getstacksize(a32dyn_cpu *c, void *d)
{
    uint32_t n = c->r[0] ? ld32(c->r[0] + 8) : 0;
    if (c->r[1]) st32(c->r[1], n < (1u << 20) ? 1u << 20 : n > (16u << 20) ? 16u << 20 : n);
    c->r[0] = 0;
}
static void x_gettid(a32dyn_cpu *c, void *d) { uint64_t t = 0; pthread_threadid_np(NULL, &t); c->r[0] = (uint32_t)t; }
static void x_getpid(a32dyn_cpu *c, void *d) { c->r[0] = (uint32_t)getpid(); }
/* A thread that yields thousands of times a second, with nothing in between, is waiting in a spin loop: Unreal Engine 3's render
 * thread waits for the game thread that way (Lockdown: 55 million sched_yield and gettimeofday calls in 5 s), and keeps a whole
 * core busy, the phone hot, for nothing. After 200 yields each within 1 ms of the last, each yield sleeps 0.2 ms instead (0.5 ms
 * after 5000): the wait ends at most that much later than it would have, and the core rests. */
static void x_sched_yield(a32dyn_cpu *c, void *d)
{
    static _Thread_local int64_t last; static _Thread_local uint32_t streak;
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    int64_t now = (int64_t)ts.tv_sec * 1000000000ll + ts.tv_nsec;
    streak = now - last < 1000000 ? streak + 1 : 0;
    if (streak > 200) {
        struct timespec sl = { 0, streak > 5000 ? 500000 : 200000 };
        nanosleep(&sl, NULL);
        clock_gettime(CLOCK_MONOTONIC, &ts);
        now = (int64_t)ts.tv_sec * 1000000000ll + ts.tv_nsec;
    } else sched_yield();
    last = now;
    c->r[0] = 0;
}
static void x_ok(a32dyn_cpu *c, void *d) { c->r[0] = 0; }

/* ------------------------------------------------------------------ setjmp / longjmp */

/* The buffer holds r4-r11, sp, lr and d8-d15. A call to setjmp is an import, so sp and lr are its caller's. */
#define JB_MAGIC 0x5E7A32B0u
static void x_setjmp(a32dyn_cpu *c, void *d)
{
    uint32_t b = c->r[0];
    if (!H(b)) { c->r[0] = 0; return; }
    st32(b, JB_MAGIC);
    for (int i = 4; i <= 11; i++) st32(b + 4u * (uint32_t)(i - 3), c->r[i]);
    st32(b + 36, c->r[13]);
    st32(b + 40, c->r[14]);
    for (int i = 0; i < 8; i++) st64(b + 48 + 8u * (uint32_t)i, c->d[8 + i]);
    c->r[0] = 0;
}
static void x_longjmp(a32dyn_cpu *c, void *d)
{
    uint32_t b = c->r[0], v = c->r[1];
    if (!H(b) || ld32(b) != JB_MAGIC) { tl_log_line("a32: longjmp to a buffer setjmp did not fill"); c->r[15] = tl_a32_sentinel(); return; }
    for (int i = 4; i <= 11; i++) c->r[i] = ld32(b + 4u * (uint32_t)(i - 3));
    c->r[13] = ld32(b + 36);
    c->r[14] = ld32(b + 40);
    for (int i = 0; i < 8; i++) {
        uint8_t *p = H(b + 48 + 8u * (uint32_t)i);
        if (p) memcpy(&c->d[8 + i], p, 8);
    }
    c->r[0] = v ? v : 1;
}

/* ------------------------------------------------------------------ process, environment, C++ runtime */

static void x_abort(a32dyn_cpu *c, void *d) { tl_log_line("a32: the game called abort()"); tl_a32_abort_report(c->r); c->r[15] = tl_a32_sentinel(); }
static void x_exit(a32dyn_cpu *c, void *d) { tl_log_line("a32: the game called exit(%d)", (int)c->r[0]); c->r[15] = tl_a32_sentinel(); }
static void x_raise(a32dyn_cpu *c, void *d)
{
    tl_log_line("a32: the game raised signal %u", c->r[0]);
    if (c->r[0] == 6 || c->r[0] == 11) c->r[15] = tl_a32_sentinel();
    c->r[0] = 0;
}
static void x_assert2(a32dyn_cpu *c, void *d)
{
    tl_log_line("a32: assertion failed: %s (%s:%u, %s)", S(ARG(c, 3)) ? S(ARG(c, 3)) : "?", S(c->r[0]) ? S(c->r[0]) : "?", c->r[1], S(c->r[2]) ? S(c->r[2]) : "?");
    c->r[15] = tl_a32_sentinel();
}
static void x_getenv(a32dyn_cpu *c, void *d)
{
    const char *n = S(c->r[0]);
    if (n && !strcmp(n, "EXTERNAL_STORAGE")) { c->r[0] = gconst("/sdcard"); return; }
    if (n && !strcmp(n, "HOME")) { c->r[0] = gconst("/data/data/app"); return; }
    c->r[0] = 0;
}
static void x_system_property_get(a32dyn_cpu *c, void *d)
{
    const char *n = S(c->r[0]);
    const char *v = "";
    if (n) {
        if (!strcmp(n, "ro.build.version.sdk")) v = "19";
        else if (!strcmp(n, "ro.build.version.release")) v = "4.4.4";
        else if (!strcmp(n, "ro.product.model")) v = "Pixel";
        else if (!strcmp(n, "ro.product.manufacturer")) v = "Google";
        else if (!strcmp(n, "ro.product.cpu.abi")) v = "armeabi-v7a";
    }
    char *o = (char *)H(c->r[1]);
    if (o) { strncpy(o, v, 91); o[91] = 0; }
    c->r[0] = (uint32_t)strlen(v);
}
static void x_sysconf(a32dyn_cpu *c, void *d)
{
    switch (c->r[0]) {
    case 0x27: case 0x28: c->r[0] = 4096; break;      /* _SC_PAGESIZE, _SC_PAGE_SIZE (Score! maps its data with the latter) */
    case 0x62: c->r[0] = (2048u << 20) / 4096; break;  /* _SC_PHYS_PAGES: 2 GiB */
    case 0x63: c->r[0] = (1024u << 20) / 4096; break;  /* _SC_AVPHYS_PAGES */
    case 5: c->r[0] = 1024; break;                    /* _SC_OPEN_MAX */
    case 0x60: case 0x61: c->r[0] = 4; break;         /* _SC_NPROCESSORS_CONF, _ONLN */
    case 6: c->r[0] = 100; break;                     /* _SC_CLK_TCK */
    default: c->r[0] = (uint32_t)-1; break;
    }
}
static void x_getuid(a32dyn_cpu *c, void *d) { c->r[0] = 10100; }
uint32_t tl_a32_lib_handle(const char *path);                 /* husk-tl-arm32.c */
uint32_t tl_a32_lookup_in(uint32_t handle, const char *name);
static void x_dlopen(a32dyn_cpu *c, void *d)
{
    /* a mapped game library gets its own handle (dlsym looks there first); anything else the old "everything" 1 */
    const char *p = c->r[0] ? S(c->r[0]) : NULL;
    uint32_t h = p ? tl_a32_lib_handle(p) : 0;
    static int logged;
    if (p && logged < 40) { logged++; tl_log_line("a32: dlopen %s -> %s", p, h ? "that library" : "all libraries"); }
    c->r[0] = h ? h : 1;
}
uint32_t tl_a32_known_import(const char *name);   /* husk-tl-arm32.c */
static void x_dlsym(a32dyn_cpu *c, void *d)
{
    const char *n = S(c->r[1]);
    uint32_t v = n ? tl_a32_lookup_in(c->r[0], n) : 0;
    if (!v && n) v = tl_a32_known_import(n);   /* libGLESv2/libandroid/libc names: the import slot, if Husk has one */
    c->r[0] = v;
}
static void x_dlerror(a32dyn_cpu *c, void *d) { c->r[0] = 0; }
static void x_cxa_guard_acquire(a32dyn_cpu *c, void *d) { uint8_t *g = H(c->r[0]); c->r[0] = g && !(g[0] & 1); }
static void x_cxa_guard_release(a32dyn_cpu *c, void *d) { uint8_t *g = H(c->r[0]); if (g) g[0] = 1; }
static void x_cxa_pure_virtual(a32dyn_cpu *c, void *d) { tl_log_line("a32: pure virtual function called"); c->r[15] = tl_a32_sentinel(); }
static void x_new(a32dyn_cpu *c, void *d) { c->r[0] = a32x_malloc(c->r[0]); }
typedef struct { uint32_t fn; } qctx;
static int qsort_cmp(void *ctx, const void *a, const void *b)
{
    return (int)tl_a32_call(((qctx *)ctx)->fn, VA(a), VA(b), 0, 0);
}
static void x_qsort(a32dyn_cpu *c, void *d)
{
    uint8_t *base = H(c->r[0]);
    if (!base || c->r[1] < 2 || !c->r[2]) return;
    qctx q = { ARG(c, 3) };
    qsort_r(base, c->r[1], c->r[2], &q, qsort_cmp);
}
static void x_bsearch(a32dyn_cpu *c, void *d)
{
    uint32_t key = c->r[0], base = c->r[1], n = c->r[2], size = c->r[3], fn = ARG(c, 4);
    uint32_t lo = 0, hi = n, r = 0;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2, el = base + mid * size;
        int k = (int)tl_a32_call(fn, key, el, 0, 0);
        if (!k) { r = el; break; }
        if (k < 0) hi = mid; else lo = mid + 1;
    }
    c->r[0] = r;
}

/* ------------------------------------------------------------------ sockets */

static int host_sockaddr(uint32_t va, uint32_t len, struct sockaddr_storage *out, socklen_t *olen)
{
    uint8_t *p = H(va);
    memset(out, 0, sizeof(*out));
    if (!p || len < 2) return -1;
    uint16_t fam; memcpy(&fam, p, 2);
    if (fam == 2 && len >= 8) {
        struct sockaddr_in *s = (struct sockaddr_in *)out;
        s->sin_len = sizeof(*s); s->sin_family = AF_INET;
        memcpy(&s->sin_port, p + 2, 2); memcpy(&s->sin_addr, p + 4, 4);
        *olen = sizeof(*s);
        return 0;
    }
    if (fam == 10 && len >= 24) {
        struct sockaddr_in6 *s = (struct sockaddr_in6 *)out;
        s->sin6_len = sizeof(*s); s->sin6_family = AF_INET6;
        memcpy(&s->sin6_port, p + 2, 2); memcpy(&s->sin6_flowinfo, p + 4, 4); memcpy(&s->sin6_addr, p + 8, 16);
        *olen = sizeof(*s);
        return 0;
    }
    return -1;
}
static void guest_sockaddr(const struct sockaddr *sa, uint32_t va, uint32_t lenva)
{
    uint8_t *p = H(va);
    if (!p || !sa) return;
    if (sa->sa_family == AF_INET) {
        const struct sockaddr_in *s = (const struct sockaddr_in *)sa;
        uint16_t fam = 2;
        memset(p, 0, 16); memcpy(p, &fam, 2); memcpy(p + 2, &s->sin_port, 2); memcpy(p + 4, &s->sin_addr, 4);
        if (lenva) st32(lenva, 16);
    }
}
static void x_socket(a32dyn_cpu *c, void *d)
{
    int dom = c->r[0] == 10 ? AF_INET6 : (int)c->r[0];
    int type = (int)(c->r[1] & 0xf);
    int fd = socket(dom, type, (int)c->r[2]);
    if (fd >= 0) {
        int one = 1;
        setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
        if (c->r[1] & 0x800) fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK);
    }
    c->r[0] = ret_errno(fd);
}
static void x_connect(a32dyn_cpu *c, void *d)
{
    struct sockaddr_storage ss; socklen_t sl = 0;
    if (host_sockaddr(c->r[1], c->r[2], &ss, &sl)) { st32(errno_va(), 97); c->r[0] = (uint32_t)-1; return; }
    /* Soccer Superstars 2012's server (port 16011) is answered inside Husk (husk-tl-ss2012-server.c): the guest's socket becomes
     * one end of a socketpair the built-in server holds the other end of, so the game needs no PC, hotspot or network */
    if (ss.ss_family == AF_INET && ntohs(((struct sockaddr_in *)&ss)->sin_port) == HUSK_SS2012_PORT) {
        int fd = husk_ss2012_connect(((struct sockaddr_in *)&ss)->sin_addr.s_addr, HUSK_SS2012_PORT);
        if (fd >= 0) {
            int gfd = (int)c->r[0], fl = fcntl(gfd, F_GETFL);
            if (dup2(fd, gfd) >= 0) {
                close(fd);
                if (fl >= 0 && (fl & O_NONBLOCK)) fcntl(gfd, F_SETFL, fcntl(gfd, F_GETFL) | O_NONBLOCK);
                static atomic_int said;
                if (!atomic_exchange(&said, 1)) tl_log_line("a32: the game's server (port %d) is answered by Husk's built-in one", HUSK_SS2012_PORT);
                c->r[0] = 0;
                return;
            }
            close(fd);
        }
    }
    c->r[0] = ret_errno(connect((int)c->r[0], (struct sockaddr *)&ss, sl));
}
static void x_bind(a32dyn_cpu *c, void *d)
{
    struct sockaddr_storage ss; socklen_t sl = 0;
    if (host_sockaddr(c->r[1], c->r[2], &ss, &sl)) { st32(errno_va(), 97); c->r[0] = (uint32_t)-1; return; }
    c->r[0] = ret_errno(bind((int)c->r[0], (struct sockaddr *)&ss, sl));
}
static void x_listen(a32dyn_cpu *c, void *d) { c->r[0] = ret_errno(listen((int)c->r[0], (int)c->r[1])); }
static void x_accept(a32dyn_cpu *c, void *d)
{
    struct sockaddr_storage ss; socklen_t sl = sizeof(ss);
    int fd = accept((int)c->r[0], (struct sockaddr *)&ss, &sl);
    if (fd >= 0) guest_sockaddr((struct sockaddr *)&ss, c->r[1], c->r[2]);
    c->r[0] = ret_errno(fd);
}
static int msg_flags(uint32_t lf)
{
    int f = 0;
    if (lf & 0x2) f |= MSG_PEEK;
    if (lf & 0x40) f |= MSG_DONTWAIT;
    if (lf & 0x100) f |= MSG_WAITALL;
    if (lf & 0x1) f |= MSG_OOB;
    return f;
}
static void x_send(a32dyn_cpu *c, void *d)
{
    uint8_t *p = H(c->r[1]);
    c->r[0] = p ? ret_errno((long)send((int)c->r[0], p, c->r[2], msg_flags(c->r[3]))) : (uint32_t)-1;
}
static void x_recv(a32dyn_cpu *c, void *d)
{
    uint8_t *p = H(c->r[1]);
    c->r[0] = p ? ret_errno((long)recv((int)c->r[0], p, c->r[2], msg_flags(c->r[3]))) : (uint32_t)-1;
}
static void x_sendto(a32dyn_cpu *c, void *d)
{
    uint8_t *p = H(c->r[1]);
    struct sockaddr_storage ss; socklen_t sl = 0;
    uint32_t to = ARG(c, 4), tolen = ARG(c, 5);
    bool has = to && !host_sockaddr(to, tolen, &ss, &sl);
    c->r[0] = p ? ret_errno((long)sendto((int)c->r[0], p, c->r[2], msg_flags(c->r[3]), has ? (struct sockaddr *)&ss : NULL, has ? sl : 0)) : (uint32_t)-1;
}
static void x_recvfrom(a32dyn_cpu *c, void *d)
{
    uint8_t *p = H(c->r[1]);
    struct sockaddr_storage ss; socklen_t sl = sizeof(ss);
    long r = p ? (long)recvfrom((int)c->r[0], p, c->r[2], msg_flags(c->r[3]), (struct sockaddr *)&ss, &sl) : -1;
    if (r >= 0 && ARG(c, 4)) guest_sockaddr((struct sockaddr *)&ss, ARG(c, 4), ARG(c, 5));
    c->r[0] = ret_errno(r);
}
static void x_shutdown(a32dyn_cpu *c, void *d) { c->r[0] = ret_errno(shutdown((int)c->r[0], (int)c->r[1])); }
static void x_inet_addr(a32dyn_cpu *c, void *d) { const char *s = S(c->r[0]); c->r[0] = s ? (uint32_t)inet_addr(s) : 0xffffffffu; }
static void x_inet_ntoa(a32dyn_cpu *c, void *d) { struct in_addr a; a.s_addr = c->r[0]; c->r[0] = gconst(inet_ntoa(a)); }
static void x_htonl(a32dyn_cpu *c, void *d) { c->r[0] = htonl(c->r[0]); }
static void x_htons(a32dyn_cpu *c, void *d) { c->r[0] = htons((uint16_t)c->r[0]); }
static bool sockopt(uint32_t level, uint32_t opt, int *hl, int *ho)
{
    if (level == 1) {   /* SOL_SOCKET */
        *hl = SOL_SOCKET;
        switch (opt) {
        case 2: *ho = SO_REUSEADDR; return true;
        case 4: *ho = SO_ERROR; return true;
        case 7: *ho = SO_SNDBUF; return true;
        case 8: *ho = SO_RCVBUF; return true;
        case 9: *ho = SO_KEEPALIVE; return true;
        case 20: *ho = SO_RCVTIMEO; return true;
        case 21: *ho = SO_SNDTIMEO; return true;
        default: return false;
        }
    }
    if (level == 6) { *hl = IPPROTO_TCP; *ho = opt == 1 ? TCP_NODELAY : (int)opt; return opt == 1; }
    *hl = (int)level; *ho = (int)opt;
    return level == 0;
}
static void x_setsockopt(a32dyn_cpu *c, void *d)
{
    int hl, ho;
    if (!sockopt(c->r[1], c->r[2], &hl, &ho)) { c->r[0] = 0; return; }
    uint32_t val = c->r[3], len = ARG(c, 4);
    if (ho == SO_RCVTIMEO || ho == SO_SNDTIMEO) {
        struct timeval tv = { (time_t)(int32_t)ld32(val), (int)(int32_t)ld32(val + 4) };
        c->r[0] = ret_errno(setsockopt((int)c->r[0], hl, ho, &tv, sizeof(tv)));
        return;
    }
    uint8_t *p = H(val);
    c->r[0] = p ? ret_errno(setsockopt((int)c->r[0], hl, ho, p, len)) : (uint32_t)-1;
}
static void x_getsockopt(a32dyn_cpu *c, void *d)
{
    int hl, ho;
    if (!sockopt(c->r[1], c->r[2], &hl, &ho)) { st32(c->r[3], 0); c->r[0] = 0; return; }
    int v = 0; socklen_t l = sizeof(v);
    int r = getsockopt((int)c->r[0], hl, ho, &v, &l);
    if (ho == SO_ERROR && v) v = linux_errno(v);
    if (r == 0) { st32(c->r[3], (uint32_t)v); st32(ARG(c, 4), 4); }
    c->r[0] = ret_errno(r);
}
static void x_getsockname(a32dyn_cpu *c, void *d)
{
    struct sockaddr_storage ss; socklen_t sl = sizeof(ss);
    int r = getsockname((int)c->r[0], (struct sockaddr *)&ss, &sl);
    if (r == 0) guest_sockaddr((struct sockaddr *)&ss, c->r[1], c->r[2]);
    c->r[0] = ret_errno(r);
}
static void x_getpeername(a32dyn_cpu *c, void *d)
{
    struct sockaddr_storage ss; socklen_t sl = sizeof(ss);
    int r = getpeername((int)c->r[0], (struct sockaddr *)&ss, &sl);
    if (r == 0) guest_sockaddr((struct sockaddr *)&ss, c->r[1], c->r[2]);
    c->r[0] = ret_errno(r);
}
static void x_select(a32dyn_cpu *c, void *d)
{
    int n = (int)c->r[0];
    if (n > FD_SETSIZE) n = FD_SETSIZE;
    fd_set fs[3]; fd_set *ps[3] = { NULL, NULL, NULL };
    uint32_t va[3] = { c->r[1], c->r[2], c->r[3] };
    for (int i = 0; i < 3; i++) if (H(va[i])) { FD_ZERO(&fs[i]); memcpy(&fs[i], H(va[i]), 128); ps[i] = &fs[i]; }
    uint32_t tva = ARG(c, 4);
    struct timeval tv, *ptv = NULL;
    if (tva) { tv.tv_sec = (time_t)(int32_t)ld32(tva); tv.tv_usec = (int)(int32_t)ld32(tva + 4); ptv = &tv; }
    int r = select(n, ps[0], ps[1], ps[2], ptv);
    for (int i = 0; i < 3; i++) if (ps[i]) memcpy(H(va[i]), &fs[i], 128);
    c->r[0] = ret_errno(r);
}
static void x_poll(a32dyn_cpu *c, void *d)
{
    /* struct pollfd is the same on both sides: int fd, short events, short revents */
    uint8_t *p = H(c->r[0]);
    c->r[0] = p ? ret_errno(poll((struct pollfd *)(void *)p, c->r[1], (int)c->r[2])) : (uint32_t)-1;
}
static void x_fcntl(a32dyn_cpu *c, void *d)
{
    int fd = (int)c->r[0], cmd = (int)c->r[1];
    if (cmd == 3) { int r = fcntl(fd, F_GETFL); c->r[0] = r < 0 ? ret_errno(r) : linux_open_flags(r); return; }
    if (cmd == 4) { c->r[0] = ret_errno(fcntl(fd, F_SETFL, host_open_flags(c->r[2]) & (O_NONBLOCK | O_APPEND))); return; }
    if (cmd == 1 || cmd == 2) { c->r[0] = ret_errno(fcntl(fd, cmd, (int)c->r[2])); return; }
    /* record locks (F_GETLK 5 / 12, F_SETLK(W) 6, 7, 13, 14): one process here, so nothing else holds one. F_GETLK
     * says so in the guest's struct flock (short l_type at 0: F_UNLCK is 2): SQLite, built into Football Heroes,
     * sets l_type = F_WRLCK, asks, and takes anything but F_UNLCK as a lock someone else holds. */
    if ((cmd == 5 || cmd == 12) && H(c->r[2])) st16(c->r[2], 2);
    c->r[0] = 0;
}
static void x_ioctl(a32dyn_cpu *c, void *d)
{
    if (c->r[1] == 0x5421) {   /* FIONBIO */
        int on = (int)ld32(c->r[2]);
        c->r[0] = ret_errno(ioctl((int)c->r[0], FIONBIO, &on));
        return;
    }
    if (c->r[1] == 0x541B) {   /* FIONREAD */
        int n = 0;
        int r = ioctl((int)c->r[0], FIONREAD, &n);
        st32(c->r[2], (uint32_t)n);
        c->r[0] = ret_errno(r);
        return;
    }
    c->r[0] = 0;
}
/* gethostbyname: struct hostent { char *h_name; char **h_aliases; int h_addrtype; int h_length; char **h_addr_list; } */
static void x_gethostbyname(a32dyn_cpu *c, void *d)
{
    const char *n = S(c->r[0]);
    struct hostent *h = n ? gethostbyname(n) : NULL;
    if (!h || h->h_addrtype != AF_INET) { c->r[0] = 0; return; }
    static _Thread_local uint32_t buf;
    if (!buf) buf = tl_a32_alloc(512);
    if (!buf) { c->r[0] = 0; return; }
    uint32_t addrs = buf + 64, list = buf + 256, name = buf + 320, nil = buf + 60;
    int k = 0;
    for (; h->h_addr_list[k] && k < 16; k++) { memcpy(H(addrs + 4u * (uint32_t)k), h->h_addr_list[k], 4); st32(list + 4u * (uint32_t)k, addrs + 4u * (uint32_t)k); }
    st32(list + 4u * (uint32_t)k, 0);
    snprintf((char *)H(name), 190, "%s", h->h_name ? h->h_name : n);
    st32(nil, 0);
    st32(buf, name); st32(buf + 4, nil); st32(buf + 8, 2); st32(buf + 12, 4); st32(buf + 16, list);
    c->r[0] = buf;
}

bool tl_net_blocked_host(const char *host);     /* husk-tl-bionic-net.c */
/* gethostbyname_r(name, struct hostent *ret, char *buf, size_t buflen, struct hostent **result, int *h_errnop): the
 * entry and its lists go in the caller's buffer. hxcpp's host_resolve (Haxe sys.net.Host) reads *result from an
 * uninitialised stack slot, so a do-nothing stub sent it through a garbage pointer. */
static void x_gethostbyname_r(a32dyn_cpu *c, void *d)
{
    const char *n = S(c->r[0]);
    uint32_t ret = c->r[1], buf = c->r[2], len = c->r[3], resp = ARG(c, 4), errp = ARG(c, 5);
    if (resp) st32(resp, 0);
    struct addrinfo hints = { 0 }, *ai = NULL;
    hints.ai_family = AF_INET; hints.ai_socktype = SOCK_STREAM;
    if (!n || !ret || !buf || tl_net_blocked_host(n) || getaddrinfo(n, NULL, &hints, &ai) != 0 || !ai) {
        if (ai) freeaddrinfo(ai);
        if (errp) st32(errp, 1);                                  /* HOST_NOT_FOUND */
        c->r[0] = 0;
        return;
    }
    uint32_t naddr = 0;
    for (struct addrinfo *a = ai; a && naddr < 8; a = a->ai_next) if (a->ai_family == AF_INET) naddr++;
    size_t nl = strlen(n) + 1;
    uint32_t need = 4u + 4u * (naddr + 1u) + 4u * naddr + (uint32_t)nl;
    if (len < need || !naddr) { freeaddrinfo(ai); if (errp) st32(errp, 1); c->r[0] = naddr ? 34u : 0u; return; }   /* ERANGE */
    uint32_t nil = buf, list = buf + 4, addrs = list + 4u * (naddr + 1u), name = addrs + 4u * naddr, k = 0;
    st32(nil, 0);
    for (struct addrinfo *a = ai; a && k < naddr; a = a->ai_next) {
        if (a->ai_family != AF_INET) continue;
        memcpy(H(addrs + 4u * k), &((struct sockaddr_in *)a->ai_addr)->sin_addr, 4);
        st32(list + 4u * k, addrs + 4u * k); k++;
    }
    st32(list + 4u * k, 0);
    memcpy(H(name), n, nl);
    freeaddrinfo(ai);
    st32(ret, name); st32(ret + 4, nil); st32(ret + 8, 2); st32(ret + 12, 4); st32(ret + 16, list);
    if (resp) st32(resp, ret);
    if (errp) st32(errp, 0);
    c->r[0] = 0;
}

/* ------------------------------------------------------------------ zlib */

/* the guest's z_stream (56 bytes): next_in, avail_in, total_in, next_out, avail_out, total_out, msg, state,
 * zalloc, zfree, opaque, data_type, adler, reserved. Each one gets a host z_stream, found by the guest address. */
typedef struct { uint32_t va; z_stream *z; } zmap;
static zmap g_z[256];
static pthread_mutex_t g_z_lk = PTHREAD_MUTEX_INITIALIZER;
static z_stream *zfind(uint32_t va, bool create)
{
    pthread_mutex_lock(&g_z_lk);
    z_stream *z = NULL;
    int freei = -1;
    for (int i = 0; i < 256; i++) {
        if (g_z[i].va == va && g_z[i].z) { z = g_z[i].z; break; }
        if (!g_z[i].z && freei < 0) freei = i;
    }
    if (!z && create && freei >= 0) { z = calloc(1, sizeof(*z)); g_z[freei].va = va; g_z[freei].z = z; }
    pthread_mutex_unlock(&g_z_lk);
    return z;
}
static void zdrop(uint32_t va)
{
    pthread_mutex_lock(&g_z_lk);
    for (int i = 0; i < 256; i++) if (g_z[i].va == va && g_z[i].z) { free(g_z[i].z); g_z[i].z = NULL; g_z[i].va = 0; }
    pthread_mutex_unlock(&g_z_lk);
}
static void zin(uint32_t va, z_stream *z)
{
    z->next_in = H(ld32(va));
    z->avail_in = ld32(va + 4);
    z->next_out = H(ld32(va + 12));
    z->avail_out = ld32(va + 16);
}
static void zout(uint32_t va, z_stream *z)
{
    st32(va, VA(z->next_in)); st32(va + 4, z->avail_in); st32(va + 8, (uint32_t)z->total_in);
    st32(va + 12, VA(z->next_out)); st32(va + 16, z->avail_out); st32(va + 20, (uint32_t)z->total_out);
    st32(va + 24, z->msg ? gconst(z->msg) : 0);
    st32(va + 28, 1);   /* state: not NULL, as a live stream's is */
    st32(va + 44, (uint32_t)z->data_type); st32(va + 48, (uint32_t)z->adler);
}
static void x_inflateInit_(a32dyn_cpu *c, void *d)
{
    z_stream *z = zfind(c->r[0], true);
    if (!z) { c->r[0] = (uint32_t)Z_MEM_ERROR; return; }
    memset(z, 0, sizeof(*z)); zin(c->r[0], z);
    int r = inflateInit(z); zout(c->r[0], z); c->r[0] = (uint32_t)r;
}
static void x_inflateInit2_(a32dyn_cpu *c, void *d)
{
    z_stream *z = zfind(c->r[0], true);
    if (!z) { c->r[0] = (uint32_t)Z_MEM_ERROR; return; }
    memset(z, 0, sizeof(*z)); zin(c->r[0], z);
    int r = inflateInit2(z, (int)c->r[1]); zout(c->r[0], z); c->r[0] = (uint32_t)r;
}
static void x_deflateInit_(a32dyn_cpu *c, void *d)
{
    z_stream *z = zfind(c->r[0], true);
    if (!z) { c->r[0] = (uint32_t)Z_MEM_ERROR; return; }
    memset(z, 0, sizeof(*z)); zin(c->r[0], z);
    int r = deflateInit(z, (int)c->r[1]); zout(c->r[0], z); c->r[0] = (uint32_t)r;
}
static void x_deflateInit2_(a32dyn_cpu *c, void *d)
{
    z_stream *z = zfind(c->r[0], true);
    if (!z) { c->r[0] = (uint32_t)Z_MEM_ERROR; return; }
    memset(z, 0, sizeof(*z)); zin(c->r[0], z);
    int r = deflateInit2(z, (int)c->r[1], (int)c->r[2], (int)c->r[3], (int)ARG(c, 4), (int)ARG(c, 5));
    zout(c->r[0], z); c->r[0] = (uint32_t)r;
}
#define ZOP(nm, call) static void x_##nm(a32dyn_cpu *c, void *d) { z_stream *z = zfind(c->r[0], false); if (!z) { c->r[0] = (uint32_t)Z_STREAM_ERROR; return; } zin(c->r[0], z); int r = call; zout(c->r[0], z); c->r[0] = (uint32_t)r; }
ZOP(inflate, inflate(z, (int)c->r[1])) ZOP(deflate, deflate(z, (int)c->r[1])) ZOP(inflateReset, inflateReset(z)) ZOP(deflateReset, deflateReset(z))
static void x_inflateEnd(a32dyn_cpu *c, void *d) { z_stream *z = zfind(c->r[0], false); int r = z ? inflateEnd(z) : Z_STREAM_ERROR; if (z) { st32(c->r[0] + 28, 0); zdrop(c->r[0]); } c->r[0] = (uint32_t)r; }
static void x_deflateEnd(a32dyn_cpu *c, void *d) { z_stream *z = zfind(c->r[0], false); int r = z ? deflateEnd(z) : Z_STREAM_ERROR; if (z) { st32(c->r[0] + 28, 0); zdrop(c->r[0]); } c->r[0] = (uint32_t)r; }
static void x_deflateBound(a32dyn_cpu *c, void *d) { z_stream *z = zfind(c->r[0], false); c->r[0] = (uint32_t)(z ? deflateBound(z, c->r[1]) : compressBound(c->r[1])); }
static void x_uncompress(a32dyn_cpu *c, void *d)
{
    uLongf n = ld32(c->r[1]);
    uint8_t *dst = H(c->r[0]), *src = H(c->r[2]);
    int r = dst && src ? uncompress(dst, &n, src, c->r[3]) : Z_BUF_ERROR;
    st32(c->r[1], (uint32_t)n);
    c->r[0] = (uint32_t)r;
}
static void x_compress(a32dyn_cpu *c, void *d)
{
    uLongf n = ld32(c->r[1]);
    uint8_t *dst = H(c->r[0]), *src = H(c->r[2]);
    int r = dst && src ? compress(dst, &n, src, c->r[3]) : Z_BUF_ERROR;
    st32(c->r[1], (uint32_t)n);
    c->r[0] = (uint32_t)r;
}
static void x_compress2(a32dyn_cpu *c, void *d)
{
    uLongf n = ld32(c->r[1]);
    uint8_t *dst = H(c->r[0]), *src = H(c->r[2]);
    int r = dst && src ? compress2(dst, &n, src, c->r[3], (int)ARG(c, 4)) : Z_BUF_ERROR;
    st32(c->r[1], (uint32_t)n);
    c->r[0] = (uint32_t)r;
}
static void x_compressBound(a32dyn_cpu *c, void *d) { c->r[0] = (uint32_t)compressBound(c->r[0]); }
static void x_crc32(a32dyn_cpu *c, void *d) { uint8_t *p = H(c->r[1]); c->r[0] = (uint32_t)crc32(c->r[0], p, p ? c->r[2] : 0); }
static void x_adler32(a32dyn_cpu *c, void *d) { uint8_t *p = H(c->r[1]); c->r[0] = (uint32_t)adler32(c->r[0], p, p ? c->r[2] : 0); }
static void x_get_crc_table(a32dyn_cpu *c, void *d)
{
    static uint32_t tab;
    if (!tab) {
        uint32_t t = tl_a32_alloc(1024);
        const z_crc_t *h = get_crc_table();
        for (int i = 0; i < 256 && t; i++) st32(t + 4u * (uint32_t)i, (uint32_t)h[i]);
        tab = t;
    }
    c->r[0] = tab;
}
static void x_zlibVersion(a32dyn_cpu *c, void *d) { c->r[0] = gconst(zlibVersion()); }
/* gzFile: a small number naming the host's */
static gzFile g_gz[256];
static void x_gzopen(a32dyn_cpu *c, void *d)
{
    char b[1100];
    const char *p = gpath(c->r[0], b, sizeof(b)), *m = S(c->r[1]);
    gzFile g = p && m ? gzopen(p, m) : NULL;
    uint32_t i = 0;
    if (g) for (i = 1; i < 256; i++) if (!g_gz[i]) { g_gz[i] = g; break; }
    if (g && i >= 256) { gzclose(g); i = 0; }
    c->r[0] = i;
}
static gzFile gz(uint32_t i) { return i && i < 256 ? g_gz[i] : NULL; }
static void x_gzread(a32dyn_cpu *c, void *d) { gzFile g = gz(c->r[0]); uint8_t *p = H(c->r[1]); c->r[0] = g && p ? (uint32_t)gzread(g, p, c->r[2]) : (uint32_t)-1; }
static void x_gzwrite(a32dyn_cpu *c, void *d) { gzFile g = gz(c->r[0]); uint8_t *p = H(c->r[1]); c->r[0] = g && p ? (uint32_t)gzwrite(g, p, c->r[2]) : 0; }
static void x_gzclose(a32dyn_cpu *c, void *d) { gzFile g = gz(c->r[0]); if (g) { g_gz[c->r[0]] = NULL; c->r[0] = (uint32_t)gzclose(g); } else c->r[0] = (uint32_t)Z_STREAM_ERROR; }
static void x_gzeof(a32dyn_cpu *c, void *d) { gzFile g = gz(c->r[0]); c->r[0] = g ? (uint32_t)gzeof(g) : 1; }
static void x_gzseek(a32dyn_cpu *c, void *d) { gzFile g = gz(c->r[0]); c->r[0] = g ? (uint32_t)gzseek(g, (int32_t)c->r[1], (int)c->r[2]) : (uint32_t)-1; }
static void x_gztell(a32dyn_cpu *c, void *d) { gzFile g = gz(c->r[0]); c->r[0] = g ? (uint32_t)gztell(g) : (uint32_t)-1; }
static void x_gzgets(a32dyn_cpu *c, void *d) { gzFile g = gz(c->r[0]); char *p = (char *)H(c->r[1]); c->r[0] = g && p && gzgets(g, p, (int)c->r[2]) ? c->r[1] : 0; }

/* ------------------------------------------------------------------ OpenSL ES: players through Husk's mixer */

/*
 * OpenSL ES as 32-bit games use it: an engine, an output mix and audio players.
 *
 * A player that reads a buffer queue of PCM (SL_DATALOCATOR_BUFFERQUEUE, or Android's simple one) plays through a stream
 * of Husk's mixer (husk-tl-dvm-audio.c, the one AudioTrack plays through). One OpenSL thread serves every player: it
 * moves queued buffers into their streams as the mixer makes room (that paces the game) and, when a buffer is all in,
 * calls the game's buffer-queue callback, as Android's audio callback thread does. One thread, not one per player: each
 * host thread that runs guest code gets a Jit of its own, and a game can make dozens of players. OpenAL Soft (Flick
 * Tennis) mixes in that callback; Football Heroes queues its effects.
 * A player that reads a file (SL_DATALOCATOR_ANDROIDFD, an asset's descriptor, or a file URI) is decoded with the mixer's
 * decoders (Ogg Vorbis, MP3, AAC, WAV) and can loop (SLSeekItf): Football Heroes PRO's music.
 * Everything else (effects, 3D, MIDI, recording) still says yes and does nothing: games seldom check the results and call
 * through the objects they should have been given.
 *
 * Every object and interface is a 16-byte guest block: [0] its method table (import slots), [4] a word the old silent
 * methods kept state in, [8] the object's index + 1 (0: an object that is gone, whose methods do nothing), [12] unused.
 */
static uint32_t data_block(uint32_t n);
static struct { uint32_t guid; const char *name; } g_sl_iid[48];
static int g_sl_niid;
static pthread_mutex_t g_sl_lk = PTHREAD_MUTEX_INITIALIZER;
static uint32_t g_sl_obj_vt, g_sl_engine_vt, g_sl_play_vt, g_sl_bq_vt, g_sl_vol_vt, g_sl_rate_vt, g_sl_seek_vt, g_sl_generic_vt;

#define SL_MAXOBJ 256
#define SL_MAXQ 64
typedef struct { int16_t *pcm; int frames, done; } slbuf;
typedef struct {
    bool used, player, quit, in_cb, eof;
    uint32_t self;                         /* the object's own block */
    struct { uint32_t guid, blk; } itf[16];
    int nitf;
    int src;                               /* 0 nothing to play, 1 a PCM buffer queue, 2 a decoded file */
    int in_ch, channels, rate, bytes, fmt; /* the queue's PCM: fmt 0 signed, 1 unsigned, 2 float */
    uint32_t state;                        /* SL_PLAYSTATE_STOPPED 1, PAUSED 2, PLAYING 3 */
    uint32_t bq_cb, bq_ctx, bq_itf, play_cb, play_ctx, play_mask, play_itf;
    slbuf q[SL_MAXQ];
    int qhead, qn, qcap;
    uint32_t played;
    unsigned gen;                          /* bumped by Clear, stop and seek: a write in flight is dropped */
    int stream;                            /* the mixer stream, -1 when there is none */
    int16_t mb, pan;
    bool mute, pan_on;
    uint16_t rate_pm;
    bool loop;
    uint32_t loop_start, loop_end;         /* ms */
    void *dec;
    int64_t dec_frames, dec_pos, seek_req;
    int16_t *pend;                         /* a file player's decoded frames not yet in the stream */
    int pend_n, pend_off;
    uint8_t *file;
    size_t flen;
    uint64_t frames_out;
    uint64_t clock_us;                     /* with no stream: when the frames written so far would have played */
    uint64_t idle_us, open_try_us;         /* nothing to play since; the last try for a stream that found none */
    uint32_t cb_fn, cb_a0, cb_a1, cb_a2;   /* a callback that is due */
    bool cb_due;
} slobj;
static slobj g_slo[SL_MAXOBJ];
static pthread_t g_sl_th;
static bool g_sl_running;
static pthread_cond_t g_sl_wake = PTHREAD_COND_INITIALIZER, g_sl_cbdone = PTHREAD_COND_INITIALIZER;

static slobj *sl_of(uint32_t itf)
{
    uint32_t k = itf ? ld32(itf + 8) : 0;
    return k && k <= SL_MAXOBJ && g_slo[k - 1].used ? &g_slo[k - 1] : NULL;
}
static uint32_t sl_block(uint32_t vt, int k)
{
    uint32_t b = data_block(16);
    if (b) { st32(b, vt); st32(b + 4, 0); st32(b + 8, k >= 0 ? (uint32_t)(k + 1) : 0); }
    return b;
}
static int sl_new(bool player)   /* g_sl_lk held */
{
    for (int k = 0; k < SL_MAXOBJ; k++) {
        slobj *o = &g_slo[k];
        if (o->used) continue;
        memset(o, 0, sizeof(*o));
        o->self = sl_block(g_sl_obj_vt, k);
        if (!o->self) return -1;
        o->used = true; o->player = player; o->state = 1; o->stream = -1; o->rate_pm = 1000;
        o->in_ch = o->channels = 2; o->rate = 44100; o->bytes = 2; o->seek_req = -1;
        return k;
    }
    static atomic_int full;
    if (!atomic_exchange(&full, 1)) tl_log_line("a32: OpenSL ES: more than %d objects at once; the rest are silent", SL_MAXOBJ);
    return -1;
}
static void sl_apply(slobj *o)   /* volume, mute, pan and playback rate onto the stream */
{
    if (o->stream < 0) return;
    float g = o->mute ? 0.0f : powf(10.0f, (float)o->mb / 2000.0f);
    float p = o->pan_on ? (float)o->pan / 1000.0f : 0.0f;
    tl_audio_stream_volume(o->stream, g * (p > 0 ? 1.0f - p : 1.0f), g * (p < 0 ? 1.0f + p : 1.0f));
    tl_audio_stream_rate(o->stream, (int)((int64_t)o->rate * o->rate_pm / 1000));
}
static uint64_t sl_now_us(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (uint64_t)t.tv_sec * 1000000u + (uint64_t)t.tv_nsec / 1000u; }
/* The player's mixer stream: opened when it has something to play, given back after a second with nothing to play
 * (sl_service), so a game that keeps dozens of effect players (cocos2d-x's OpenSL engine preloads one per effect) does
 * not hold dozens of the mixer's 64 streams. */
static bool sl_stream(slobj *o)
{
    if (o->stream >= 0 && tl_audio_stream_alive(o->stream)) return true;
    o->stream = -1;
    uint64_t now = sl_now_us();
    if (o->open_try_us && now < o->open_try_us + 200000u) return false;   /* none free a moment ago: the clock paces it */
    o->open_try_us = now;
    o->stream = tl_audio_stream_open(o->rate, o->channels);
    if (o->stream < 0) return false;
    o->open_try_us = 0;
    sl_apply(o);
    tl_audio_stream_play(o->stream, o->state == 3);
    return true;
}
static void sl_release(slobj *o) { if (o->stream >= 0) tl_audio_stream_close(o->stream); o->stream = -1; o->idle_us = 0; }
/* Has everything written been heard? */
static bool sl_drained(slobj *o) { return o->stream >= 0 ? tl_audio_stream_pending(o->stream) == 0 : sl_now_us() >= o->clock_us; }
/* Frames into the player's stream, no more than about 60 ms ahead of what is heard, as a device's buffer: a buffer-queue
 * callback then comes about when Android's would, and a game that stops or clears a player right after it cuts nothing
 * that was never played. With no stream (none free, or the mixer was reset by a game switch) the pace a device would
 * keep, so the game's callbacks still come. 0 when there is no room now. */
static int sl_put(slobj *o, const int16_t *pcm, int frames, int rate)
{
    if (frames <= 0) return 0;
    if (frames > 1024) frames = 1024;
    o->idle_us = 0;
    if (sl_stream(o)) {
        int mr = tl_audio_mixer_rate(), cap = mr * 60 / 1000, ahead = tl_audio_stream_pending(o->stream);
        if (ahead >= cap) return 0;
        int room = (int)((int64_t)(cap - ahead) * (rate > 0 ? rate : mr) / mr) + 64;
        return tl_audio_stream_write(o->stream, pcm, frames < room ? frames : room, false);
    }
    uint64_t now = sl_now_us();
    if (!o->clock_us || o->clock_us + 200000u < now) o->clock_us = now;
    if (o->clock_us > now + 60000u) return 0;   /* 60 ms ahead, as a small device buffer would be */
    o->clock_us += (uint64_t)frames * 1000000u / (uint64_t)(rate > 0 ? rate : 44100);
    return frames;
}
static void sl_finish(slobj *o)   /* g_sl_lk held: free what a destroyed player holds */
{
    for (int i = 0; i < SL_MAXQ; i++) { free(o->q[i].pcm); o->q[i].pcm = NULL; }
    if (o->dec) tl_audio_decoder_close(o->dec);
    o->dec = NULL;
    free(o->file); o->file = NULL;
    free(o->pend); o->pend = NULL;
    if (o->stream >= 0) tl_audio_stream_close(o->stream);
    o->stream = -1;
    o->used = false;
}
/* One step of a playing player: some frames into its stream, or a buffer finished (its callback made due), or the file's
 * end. 0 when it can do nothing now. g_sl_lk held. */
static int sl_step(slobj *o)
{
    int rate = (int)((int64_t)o->rate * o->rate_pm / 1000), ch = o->channels;
    if (o->src == 1) {
        if (!o->qn) return 0;
        slbuf *b = &o->q[o->qhead];
        if (b->done < b->frames && b->pcm) {
            int w = sl_put(o, b->pcm + (size_t)b->done * (size_t)ch, b->frames - b->done, rate);
            if (w <= 0) return 0;
            b->done += w;
            o->frames_out += (uint64_t)w;
            if (b->done < b->frames) return 1;
        }
        free(b->pcm); b->pcm = NULL;
        o->qhead = (o->qhead + 1) % SL_MAXQ; o->qn--; o->played++;
        if (o->bq_cb) { o->cb_due = true; o->cb_fn = o->bq_cb; o->cb_a0 = o->bq_itf; o->cb_a1 = o->bq_ctx; o->cb_a2 = 0; }   /* (caller, context) */
        return 1;
    }
    if (o->src != 2 || !o->dec) return 0;
    if (o->seek_req >= 0) {
        tl_audio_decoder_seek(o->dec, o->seek_req);
        o->dec_pos = o->seek_req; o->seek_req = -1; o->pend_n = o->pend_off = 0; o->eof = false;
    }
    if (o->eof) {   /* all of it written: the end is reported once it has been heard (cocos2d-x stops the player then) */
        if (!sl_drained(o)) return 0;
        o->state = 2;   /* at its end a player pauses, and says so (SL_PLAYEVENT_HEADATEND) */
        if (o->play_cb && (o->play_mask & 1)) { o->cb_due = true; o->cb_fn = o->play_cb; o->cb_a0 = o->play_itf; o->cb_a1 = o->play_ctx; o->cb_a2 = 1; }
        return 1;
    }
    if (o->pend_off >= o->pend_n) {
        int64_t end = o->dec_frames;
        if (o->loop && o->loop_end && o->loop_end != 0xFFFFFFFFu) {
            int64_t e = (int64_t)o->loop_end * o->rate / 1000;
            if (e > 0 && (end <= 0 || e < end)) end = e;
        }
        int want = 2048;
        if (end > 0 && o->dec_pos + want > end) want = (int)(end - o->dec_pos);
        if (!o->pend) o->pend = malloc(2048 * 2 * sizeof(int16_t));
        int got = !o->eof && want > 0 && o->pend ? tl_audio_decoder_read(o->dec, o->pend, want) : 0;
        if (got <= 0) {
            if (o->loop) { o->seek_req = (int64_t)o->loop_start * o->rate / 1000; return 1; }
            o->eof = true;
            return 1;
        }
        o->pend_n = got; o->pend_off = 0; o->dec_pos += got;
    }
    int w = sl_put(o, o->pend + (size_t)o->pend_off * (size_t)ch, o->pend_n - o->pend_off, rate);
    if (w <= 0) return 0;
    o->pend_off += w;
    o->frames_out += (uint64_t)w;
    return 1;
}
static void *sl_service(void *arg)
{
    (void)arg;
    { void tl_thread_altstack(void); tl_thread_altstack(); }
#if defined(__APPLE__)
    pthread_setname_np("husk-opensl");
#endif
    pthread_mutex_lock(&g_sl_lk);
    for (;;) {
        bool busy = false;
        for (int k = 0; k < SL_MAXOBJ; k++) {
            slobj *o = &g_slo[k];
            for (int pass = 0; pass < 16 && o->used && o->player && !o->quit && o->state == 3; pass++) {
                if (!sl_step(o)) break;
                busy = true;
                if (!o->cb_due) continue;
                uint32_t fn = o->cb_fn, a0 = o->cb_a0, a1 = o->cb_a1, a2 = o->cb_a2;
                o->cb_due = false;
                o->in_cb = true;
                pthread_mutex_unlock(&g_sl_lk);
                tl_a32_call(fn, a0, a1, a2, 0);   /* slBufferQueueCallback(caller, context), slPlayCallback(caller, context, event) */
                pthread_mutex_lock(&g_sl_lk);
                o->in_cb = false;
                pthread_cond_broadcast(&g_sl_cbdone);
            }
        }
        uint64_t now = sl_now_us();
        for (int k = 0; k < SL_MAXOBJ; k++) {   /* a stream a player has had nothing for since a second goes back to the mixer */
            slobj *o = &g_slo[k];
            if (!o->used || !o->player || o->stream < 0) continue;
            bool idle = o->state == 1 || o->eof || (o->src == 1 && o->qn == 0) || (o->state == 2 && o->src != 2);
            if (!idle) { o->idle_us = 0; continue; }
            if (!o->idle_us) o->idle_us = now;
            else if (now - o->idle_us > 1000000u && tl_audio_stream_pending(o->stream) == 0) sl_release(o);
        }
        if (!busy) {   /* the mixer is full or nothing plays: look again in 5 ms, or when a game call wakes us */
            struct timespec ts;
            clock_gettime(CLOCK_REALTIME, &ts);
            ts.tv_nsec += 5000000;
            if (ts.tv_nsec >= 1000000000) { ts.tv_sec++; ts.tv_nsec -= 1000000000; }
            pthread_cond_timedwait(&g_sl_wake, &g_sl_lk, &ts);
        }
    }
    return NULL;
}
static void sl_kick(void)   /* g_sl_lk held: something to play; start the OpenSL thread the first time */
{
    if (!g_sl_running) {
        pthread_attr_t at;
        pthread_attr_init(&at);
        pthread_attr_setstacksize(&at, 4u << 20);    /* it runs the game's buffer callbacks, which may call anything */
        pthread_attr_setdetachstate(&at, PTHREAD_CREATE_DETACHED);
        if (pthread_create(&g_sl_th, &at, sl_service, NULL) == 0) g_sl_running = true;
        pthread_attr_destroy(&at);
    }
    pthread_cond_broadcast(&g_sl_wake);
}

/* the methods that keep no state, as before */
static void sl_ok(a32dyn_cpu *c, void *d) { c->r[0] = 0; }
static void sl_out0(a32dyn_cpu *c, void *d) { st32(c->r[1], 0); c->r[0] = 0; }                     /* Get*(self, *out) */
static void sl_out00(a32dyn_cpu *c, void *d) { st32(c->r[1], 0); st32(c->r[2], 0); c->r[0] = 0; }  /* Get*(self, *a, *b) */
static void sl_obj_state(a32dyn_cpu *c, void *d) { st32(c->r[1], 2); c->r[0] = 0; }               /* SL_OBJECT_STATE_REALIZED */
static void sl_rate_caps(a32dyn_cpu *c, void *d) { st32(c->r[2], 0x2); c->r[0] = 0; }     /* GetCapabilitiesOfRate: NOPITCHCORAUDIO */
static void sl_rate_range(a32dyn_cpu *c, void *d)   /* GetRateRange(self, index, *min, *max, *step, *caps): 0.5x..2x */
{
    if (c->r[1] != 0) { c->r[0] = 2; return; }     /* SL_RESULT_PARAMETER_INVALID: one range */
    st16(c->r[2], 500); st16(c->r[3], 2000);
    uint32_t step = ARG(c, 4), caps = ARG(c, 5);
    if (step) st16(step, 10);
    if (caps) st32(caps, 0x2);
    c->r[0] = 0;
}

static uint32_t sl_table(const char *const *names, int n)
{
    uint32_t vt = data_block(4u * (uint32_t)n);
    for (int i = 0; vt && i < n; i++) st32(vt + 4u * (uint32_t)i, tl_a32_import(names[i]));
    return vt;
}
static void sl_tables(void)
{
    if (g_sl_obj_vt) return;
    static const char *const obj[] = {   /* Realize Resume GetState GetInterface RegisterCallback AbortAsyncOperation Destroy
                                            SetPriority GetPriority SetLossOfControlInterfaces */
        "__husk_sl_realize", "__husk_sl_ok", "__husk_sl_obj_state", "__husk_sl_get_itf", "__husk_sl_ok", "__husk_sl_ok",
        "__husk_sl_destroy", "__husk_sl_ok", "__husk_sl_out00", "__husk_sl_ok" };
    static const char *const eng[] = {   /* Create LEDDevice VibraDevice AudioPlayer AudioRecorder MidiPlayer Listener
                                            3DGroup OutputMix MetadataExtractor ExtensionObject; Query*; IsExtensionSupported */
        "__husk_sl_create", "__husk_sl_create", "__husk_sl_player", "__husk_sl_create", "__husk_sl_create",
        "__husk_sl_create", "__husk_sl_create", "__husk_sl_create", "__husk_sl_create", "__husk_sl_create",
        "__husk_sl_out0", "__husk_sl_ok", "__husk_sl_out0", "__husk_sl_ok", "__husk_sl_out0" };
    static const char *const play[] = {  /* SetPlayState GetPlayState GetDuration GetPosition RegisterCallback
                                            SetCallbackEventsMask GetCallbackEventsMask SetMarkerPosition ClearMarkerPosition
                                            GetMarkerPosition SetPositionUpdatePeriod GetPositionUpdatePeriod */
        "__husk_sl_set_play", "__husk_sl_get_play", "__husk_sl_duration", "__husk_sl_position", "__husk_sl_play_cb",
        "__husk_sl_play_mask", "__husk_sl_play_getmask", "__husk_sl_ok", "__husk_sl_ok", "__husk_sl_out0", "__husk_sl_ok",
        "__husk_sl_out0" };
    static const char *const bq[] = {    /* Enqueue Clear GetState RegisterCallback */
        "__husk_sl_bq_enqueue", "__husk_sl_bq_clear", "__husk_sl_bq_state", "__husk_sl_bq_cb" };
    static const char *const vol[] = {   /* SetVolumeLevel GetVolumeLevel GetMaxVolumeLevel SetMute GetMute
                                            EnableStereoPosition IsEnabledStereoPosition SetStereoPosition GetStereoPosition */
        "__husk_sl_vol_set", "__husk_sl_vol_get", "__husk_sl_vol_max", "__husk_sl_vol_mute", "__husk_sl_vol_getmute",
        "__husk_sl_vol_pan_on", "__husk_sl_vol_getpan_on", "__husk_sl_vol_pan", "__husk_sl_vol_getpan" };
    static const char *const rate[] = {  /* SetRate GetRate SetPropertyConstraints GetProperties GetCapabilitiesOfRate GetRateRange */
        "__husk_sl_set_rate", "__husk_sl_get_rate", "__husk_sl_ok", "__husk_sl_out0", "__husk_sl_rate_caps", "__husk_sl_rate_range" };
    static const char *const seek[] = {  /* SetPosition SetLoop GetLoop */
        "__husk_sl_seek", "__husk_sl_set_loop", "__husk_sl_get_loop" };
    static const char *gen[32];
    for (int i = 0; i < 32; i++) gen[i] = "__husk_sl_ok";
    g_sl_engine_vt = sl_table(eng, 15);
    g_sl_play_vt = sl_table(play, 12);
    g_sl_bq_vt = sl_table(bq, 4);
    g_sl_vol_vt = sl_table(vol, 9);
    g_sl_rate_vt = sl_table(rate, 6);
    g_sl_seek_vt = sl_table(seek, 3);
    g_sl_generic_vt = sl_table(gen, 32);
    g_sl_obj_vt = sl_table(obj, 10);
}

/* objects */
static void sl_create(a32dyn_cpu *c, void *d)   /* Engine::Create*(self, SLObjectItf *out, ...): an object with no sound */
{
    pthread_mutex_lock(&g_sl_lk);
    sl_tables();
    int k = sl_new(false);
    st32(c->r[1], k >= 0 ? g_slo[k].self : sl_block(g_sl_obj_vt, -1));
    pthread_mutex_unlock(&g_sl_lk);
    c->r[0] = 0;
}
static uint8_t *sl_read_fd(int fd, int64_t off, int64_t len, size_t *n)
{
    struct stat st;
    if (len < 0) { if (fstat(fd, &st) != 0 || st.st_size <= off) return NULL; len = st.st_size - off; }
    if (len <= 0 || len > (256 << 20)) return NULL;
    uint8_t *b = malloc((size_t)len);
    size_t got = 0;
    while (b && got < (size_t)len) {
        ssize_t r = pread(fd, b + got, (size_t)len - got, (off_t)(off + (int64_t)got));
        if (r <= 0) break;
        got += (size_t)r;
    }
    if (!got) { free(b); return NULL; }
    *n = got;
    return b;
}
/* Engine::CreateAudioPlayer(self, SLObjectItf *out, SLDataSource *src, SLDataSink *sink, n, ids, required) */
static void sl_player(a32dyn_cpu *c, void *d)
{
    uint32_t src = c->r[2];
    uint32_t loc = src ? ld32(src) : 0, fmt = src ? ld32(src + 4) : 0, lt = loc ? ld32(loc) : 0;
    pthread_mutex_lock(&g_sl_lk);
    sl_tables();
    int k = sl_new(true);
    if (k < 0) { st32(c->r[1], sl_block(g_sl_obj_vt, -1)); pthread_mutex_unlock(&g_sl_lk); c->r[0] = 0; return; }
    slobj *o = &g_slo[k];
    const char *what = "nothing it can play";
    if (lt == 6 || lt == 0x800007BDu) {   /* SL_DATALOCATOR_BUFFERQUEUE, SL_DATALOCATOR_ANDROIDSIMPLEBUFFERQUEUE */
        uint32_t nb = ld32(loc + 4);
        o->qcap = nb < 1 ? 1 : nb > SL_MAXQ ? SL_MAXQ : (int)nb;
        uint32_t ft = fmt ? ld32(fmt) : 0;
        if (ft == 2 || ft == 4) {          /* SL_DATAFORMAT_PCM; Android's PCM_EX (rate in Hz, a representation) */
            uint32_t ch = ld32(fmt + 4), sr = ld32(fmt + 8), bits = ld32(fmt + 12), cont = ld32(fmt + 16);
            o->in_ch = ch < 1 ? 1 : (int)ch;
            o->channels = o->in_ch >= 2 ? 2 : 1;
            o->rate = (int)(sr >= 1000000 ? sr / 1000 : sr);   /* milliHz (SL_SAMPLINGRATE_44_1); some pass Hz */
            if (o->rate < 1000 || o->rate > 192000) o->rate = 44100;
            uint32_t b = cont ? cont : bits;
            o->bytes = b == 8 ? 1 : b == 24 ? 3 : b == 32 ? 4 : 2;
            o->fmt = o->bytes == 1 ? 1 : 0;
            if (ft == 4 && ld32(fmt + 28) == 3) o->fmt = 2;
            o->src = 1;
            what = "a PCM buffer queue";
        }
    } else if (lt == 0x800007BCu) {       /* SL_DATALOCATOR_ANDROIDFD { type, fd, int64 offset, int64 length } */
        int64_t off = (int64_t)((uint64_t)ld32(loc + 8) | ((uint64_t)ld32(loc + 12) << 32));
        int64_t len = (int64_t)((uint64_t)ld32(loc + 16) | ((uint64_t)ld32(loc + 20) << 32));
        o->file = sl_read_fd((int)ld32(loc + 4), off, len, &o->flen);   /* now: the game may close the descriptor */
        if (o->file) { o->src = 2; what = "a file (descriptor)"; }
    } else if (lt == 1) {                 /* SL_DATALOCATOR_URI { type, char *uri } */
        const char *u = S(ld32(loc + 4));
        if (u && !strncmp(u, "file://", 7)) u += 7;
        char b[1100];
        const char *h = u ? tl_path_resolve(u, b, sizeof(b)) : NULL;
        int fd = h ? open(h, O_RDONLY) : -1;
        if (fd >= 0) { o->file = sl_read_fd(fd, 0, -1, &o->flen); close(fd); }
        if (o->file) { o->src = 2; what = "a file"; }
    }
    static atomic_int said;
    if (atomic_fetch_add(&said, 1) < 12)
        tl_log_line("a32: OpenSL ES player %d: %s%s", k, what,
                    o->src == 1 ? (o->fmt == 2 ? " (float)" : o->bytes == 1 ? " (8-bit)" : "") : "");
    st32(c->r[1], o->self);
    pthread_mutex_unlock(&g_sl_lk);
    c->r[0] = 0;
}
static void sl_realize(a32dyn_cpu *c, void *d)
{
    pthread_mutex_lock(&g_sl_lk);
    slobj *o = sl_of(c->r[0]);
    if (o && o->player && o->src && o->stream < 0) {
        if (o->src == 2 && o->file && !o->dec) {
            int rate = 0, ch = 0; int64_t fr = 0;
            o->dec = tl_audio_decoder_open(o->file, o->flen, &rate, &ch, &fr);   /* takes the bytes */
            o->file = NULL;
            if (o->dec && rate > 0 && ch > 0) { o->rate = rate; o->channels = ch; o->dec_frames = fr; }
            else {
                if (o->dec) tl_audio_decoder_close(o->dec);
                o->dec = NULL; o->src = 0;
                tl_log_line("a32: OpenSL ES player %d: its file could not be decoded; it stays silent", (int)(o - g_slo));
            }
        }
        /* its mixer stream is opened when it has something to play (sl_stream) */
    }
    pthread_mutex_unlock(&g_sl_lk);
    c->r[0] = 0;
}
static void sl_destroy(a32dyn_cpu *c, void *d)
{
    pthread_mutex_lock(&g_sl_lk);
    slobj *o = sl_of(c->r[0]);
    if (o && c->r[0] == o->self) {
        st32(o->self + 8, 0);   /* its interfaces now name nothing: calls through them do nothing */
        for (int i = 0; i < o->nitf; i++) st32(o->itf[i].blk + 8, 0);
        o->quit = true;
        /* as on Android, Destroy waits for a callback of this player in progress -- unless it is called from that callback */
        while (o->in_cb && !(g_sl_running && pthread_equal(g_sl_th, pthread_self()))) pthread_cond_wait(&g_sl_cbdone, &g_sl_lk);
        sl_finish(o);
    }
    pthread_mutex_unlock(&g_sl_lk);
    c->r[0] = 0;
}
/* a game being ended: no player calls back into it again (its callbacks return at once meanwhile), each one is finished */
static atomic_int g_sl_quit_done;      /* cleared for the next game (a32x_new_game) */
static void sl_quit_all(void)
{
    atomic_int *const done_p = &g_sl_quit_done;
    pthread_mutex_lock(&g_sl_lk);
    for (int k = 0; k < SL_MAXOBJ; k++) if (g_slo[k].used) g_slo[k].quit = true;
    bool busy = false;
    for (int k = 0; k < SL_MAXOBJ; k++) if (g_slo[k].used && g_slo[k].in_cb) busy = true;
    if (!busy && !atomic_exchange(done_p, 1)) {
        int n = 0;
        for (int k = 0; k < SL_MAXOBJ; k++) if (g_slo[k].used) { sl_finish(&g_slo[k]); n++; }
        if (n) tl_log_line("a32: OpenSL ES: the ended game's %d object(s) finished", n);
    }
    pthread_mutex_unlock(&g_sl_lk);
}
static void sl_get_itf(a32dyn_cpu *c, void *d)   /* Object::GetInterface(self, iid, void *out) */
{
    pthread_mutex_lock(&g_sl_lk);
    sl_tables();
    uint32_t guid = c->r[1];
    const char *nm = "";
    for (int i = 0; i < g_sl_niid; i++) if (g_sl_iid[i].guid == guid) { nm = g_sl_iid[i].name; break; }
    uint32_t vt = g_sl_generic_vt;
    if (!strcmp(nm, "SL_IID_ENGINE")) vt = g_sl_engine_vt;
    else if (!strcmp(nm, "SL_IID_PLAY")) vt = g_sl_play_vt;
    else if (strstr(nm, "BUFFERQUEUE")) vt = g_sl_bq_vt;
    else if (!strcmp(nm, "SL_IID_VOLUME")) vt = g_sl_vol_vt;
    else if (!strcmp(nm, "SL_IID_PLAYBACKRATE")) vt = g_sl_rate_vt;
    else if (!strcmp(nm, "SL_IID_SEEK")) vt = g_sl_seek_vt;
    slobj *o = sl_of(c->r[0]);
    uint32_t blk = 0;
    for (int i = 0; o && i < o->nitf; i++) if (o->itf[i].guid == guid) blk = o->itf[i].blk;
    if (!blk) {
        blk = sl_block(vt, o ? (int)(o - g_slo) : -1);
        if (o && blk && o->nitf < 16) { o->itf[o->nitf].guid = guid; o->itf[o->nitf].blk = blk; o->nitf++; }
    }
    st32(c->r[2], blk);
    pthread_mutex_unlock(&g_sl_lk);
    c->r[0] = 0;
}

/* SLPlayItf */
static void sl_set_play(a32dyn_cpu *c, void *d)
{
    uint32_t st = c->r[1];
    pthread_mutex_lock(&g_sl_lk);
    st32(c->r[0] + 4, st);
    slobj *o = sl_of(c->r[0]);
    if (o && o->player && st >= 1 && st <= 3 && st != o->state) {
        o->state = st;
        if (st == 1) {   /* stopped: back to the start of what is queued, or of the file; the stream goes back */
            o->gen++;
            if (o->src == 1 && o->qn) o->q[o->qhead].done = 0;
            if (o->src == 2) o->seek_req = 0;
            o->frames_out = 0;
            sl_release(o);
        } else if (o->stream >= 0) tl_audio_stream_play(o->stream, st == 3);
        /* played again from its end, it starts over, as Android's do (cocos2d-x replays a finished effect so) */
        if (st == 3 && o->src == 2 && o->eof) o->seek_req = 0;
        if (st == 3 && o->src) { o->clock_us = 0; sl_kick(); }
    }
    pthread_mutex_unlock(&g_sl_lk);
    c->r[0] = 0;
}
static void sl_get_play(a32dyn_cpu *c, void *d)
{
    pthread_mutex_lock(&g_sl_lk);
    slobj *o = sl_of(c->r[0]);
    uint32_t s = o && o->player ? o->state : ld32(c->r[0] + 4);
    pthread_mutex_unlock(&g_sl_lk);
    st32(c->r[1], s ? s : 1);
    c->r[0] = 0;
}
static void sl_duration(a32dyn_cpu *c, void *d)
{
    pthread_mutex_lock(&g_sl_lk);
    slobj *o = sl_of(c->r[0]);
    uint32_t ms = o && o->src == 2 && o->dec_frames > 0 && o->rate > 0 ? (uint32_t)(o->dec_frames * 1000 / o->rate) : 0xFFFFFFFFu;   /* SL_TIME_UNKNOWN */
    pthread_mutex_unlock(&g_sl_lk);
    st32(c->r[1], ms);
    c->r[0] = 0;
}
static void sl_position(a32dyn_cpu *c, void *d)
{
    pthread_mutex_lock(&g_sl_lk);
    slobj *o = sl_of(c->r[0]);
    uint32_t ms = 0;
    if (o && o->rate > 0) ms = (uint32_t)((o->src == 2 ? (uint64_t)o->dec_pos : o->frames_out) * 1000 / (uint64_t)o->rate);
    pthread_mutex_unlock(&g_sl_lk);
    st32(c->r[1], ms);
    c->r[0] = 0;
}
static void sl_play_cb(a32dyn_cpu *c, void *d)
{
    pthread_mutex_lock(&g_sl_lk);
    slobj *o = sl_of(c->r[0]);
    if (o) { o->play_cb = c->r[1]; o->play_ctx = c->r[2]; o->play_itf = c->r[0]; }
    pthread_mutex_unlock(&g_sl_lk);
    c->r[0] = 0;
}
static void sl_play_mask(a32dyn_cpu *c, void *d)
{
    pthread_mutex_lock(&g_sl_lk);
    slobj *o = sl_of(c->r[0]);
    if (o) o->play_mask = c->r[1];
    pthread_mutex_unlock(&g_sl_lk);
    c->r[0] = 0;
}
static void sl_play_getmask(a32dyn_cpu *c, void *d)
{
    pthread_mutex_lock(&g_sl_lk);
    slobj *o = sl_of(c->r[0]);
    uint32_t m = o ? o->play_mask : 0;
    pthread_mutex_unlock(&g_sl_lk);
    st32(c->r[1], m);
    c->r[0] = 0;
}

/* SLBufferQueueItf / SLAndroidSimpleBufferQueueItf */
static void sl_bq_enqueue(a32dyn_cpu *c, void *d)   /* Enqueue(self, const void *buffer, size) */
{
    uint32_t buf = c->r[1], size = c->r[2], r = 0;
    pthread_mutex_lock(&g_sl_lk);
    slobj *o = sl_of(c->r[0]);
    if (o && o->player && o->src == 1) {
        if (o->qn >= o->qcap) r = 7;   /* SL_RESULT_BUFFER_INSUFFICIENT */
        else {
            int bpf = o->bytes * o->in_ch, frames = bpf > 0 ? (int)(size / (uint32_t)bpf) : 0, ch = o->channels;
            const uint8_t *s = H(buf);
            int16_t *pcm = frames > 0 && s ? malloc((size_t)frames * (size_t)ch * sizeof(int16_t)) : NULL;
            if (!pcm) frames = 0;
            for (int f = 0; f < frames; f++)
                for (int k = 0; k < ch; k++) {
                    const uint8_t *p = s + (size_t)f * (size_t)bpf + (size_t)k * (size_t)o->bytes;
                    int16_t v;
                    if (o->bytes == 1) v = (int16_t)((p[0] - 128) << 8);
                    else if (o->bytes == 2) v = (int16_t)(p[0] | (p[1] << 8));
                    else if (o->bytes == 3) v = (int16_t)(p[1] | (p[2] << 8));
                    else if (o->fmt == 2) { float x; memcpy(&x, p, 4); x = x > 1.0f ? 1.0f : x < -1.0f ? -1.0f : x; v = (int16_t)(x * 32767.0f); }
                    else v = (int16_t)(p[2] | (p[3] << 8));
                    pcm[(size_t)f * (size_t)ch + (size_t)k] = v;
                }
            slbuf *b = &o->q[(o->qhead + o->qn) % SL_MAXQ];
            b->pcm = pcm; b->frames = frames; b->done = 0;
            o->qn++;
            if (o->state == 3) sl_kick();
        }
    }
    pthread_mutex_unlock(&g_sl_lk);
    c->r[0] = r;
}
static void sl_bq_clear(a32dyn_cpu *c, void *d)
{
    pthread_mutex_lock(&g_sl_lk);
    slobj *o = sl_of(c->r[0]);
    if (o && o->player) {
        for (int i = 0; i < o->qn; i++) { slbuf *b = &o->q[(o->qhead + i) % SL_MAXQ]; free(b->pcm); b->pcm = NULL; }
        o->qn = 0; o->gen++;
        if (o->stream >= 0) tl_audio_stream_flush(o->stream);
    }
    pthread_mutex_unlock(&g_sl_lk);
    c->r[0] = 0;
}
static void sl_bq_state(a32dyn_cpu *c, void *d)   /* GetState(self, { count, playIndex }) */
{
    pthread_mutex_lock(&g_sl_lk);
    slobj *o = sl_of(c->r[0]);
    uint32_t n = o ? (uint32_t)o->qn : 0, idx = o ? o->played : 0;
    pthread_mutex_unlock(&g_sl_lk);
    st32(c->r[1], n); st32(c->r[1] + 4, idx);
    c->r[0] = 0;
}
static void sl_bq_cb(a32dyn_cpu *c, void *d)   /* RegisterCallback(self, callback, context) */
{
    pthread_mutex_lock(&g_sl_lk);
    slobj *o = sl_of(c->r[0]);
    if (o) { o->bq_cb = c->r[1]; o->bq_ctx = c->r[2]; o->bq_itf = c->r[0]; }
    pthread_mutex_unlock(&g_sl_lk);
    c->r[0] = 0;
}

/* SLVolumeItf: SLmillibel and SLpermille are 16-bit */
#define SL_VOL(nm, body) static void nm(a32dyn_cpu *c, void *d) { pthread_mutex_lock(&g_sl_lk); slobj *o = sl_of(c->r[0]); (void)o; body; pthread_mutex_unlock(&g_sl_lk); c->r[0] = 0; }
SL_VOL(sl_vol_set, if (o) { int16_t mb = (int16_t)c->r[1]; o->mb = mb > 0 ? 0 : mb; sl_apply(o); })
SL_VOL(sl_vol_get, st16(c->r[1], (uint16_t)(o ? o->mb : 0)))
SL_VOL(sl_vol_max, st16(c->r[1], 0))
SL_VOL(sl_vol_mute, if (o) { o->mute = c->r[1] != 0; sl_apply(o); })
SL_VOL(sl_vol_getmute, st32(c->r[1], o && o->mute ? 1 : 0))
SL_VOL(sl_vol_pan_on, if (o) { o->pan_on = c->r[1] != 0; sl_apply(o); })
SL_VOL(sl_vol_getpan_on, st32(c->r[1], o && o->pan_on ? 1 : 0))
SL_VOL(sl_vol_pan, if (o) { int16_t p = (int16_t)c->r[1]; o->pan = p > 1000 ? 1000 : p < -1000 ? -1000 : p; sl_apply(o); })
SL_VOL(sl_vol_getpan, st16(c->r[1], (uint16_t)(o ? o->pan : 0)))
/* SLPlaybackRateItf: 0.5x..2x, by resampling (pitch moves with it, as Android's NOPITCHCORAUDIO) */
SL_VOL(sl_set_rate, st32(c->r[0] + 4, c->r[1] & 0xffff); if (o) { int16_t r = (int16_t)c->r[1]; o->rate_pm = (uint16_t)(r < 500 ? 500 : r > 2000 ? 2000 : r); sl_apply(o); })
SL_VOL(sl_get_rate, st16(c->r[1], (uint16_t)(o ? o->rate_pm : (ld32(c->r[0] + 4) ? ld32(c->r[0] + 4) : 1000))))
/* SLSeekItf: SetPosition(self, ms, mode), SetLoop(self, on, start ms, end ms), GetLoop(self, *on, *start, *end) */
SL_VOL(sl_seek, if (o && o->src == 2) { o->seek_req = (int64_t)c->r[1] * o->rate / 1000; o->gen++; if (o->stream >= 0) tl_audio_stream_flush(o->stream); if (o->state == 3) sl_kick(); })
SL_VOL(sl_set_loop, if (o) { o->loop = c->r[1] != 0; o->loop_start = c->r[2]; o->loop_end = c->r[3]; })
SL_VOL(sl_get_loop, st32(c->r[1], o && o->loop ? 1 : 0); st32(c->r[2], o ? o->loop_start : 0); st32(c->r[3], o ? o->loop_end : 0xFFFFFFFFu))
#undef SL_VOL

static void x_slCreateEngine(a32dyn_cpu *c, void *d)   /* slCreateEngine(SLObjectItf *out, ...) */
{
    static atomic_int said;
    if (!atomic_exchange(&said, 1)) tl_log_line("a32: OpenSL ES engine made (players play through Husk's mixer)");
    sl_create(&(a32dyn_cpu){ .r = { 0, c->r[0] } }, NULL);
    c->r[0] = 0;
}

/* ------------------------------------------------------------------ allocation stats */

static _Atomic uint64_t g_nstat[A32X_NSTATS], g_bstat[A32X_NSTATS];
static _Atomic int64_t g_stat_last;
void a32x_note(int what, uint64_t bytes)
{
    if (what < 0 || what >= A32X_NSTATS) return;
    atomic_fetch_add(&g_nstat[what], 1);
    atomic_fetch_add(&g_bstat[what], bytes);
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    int64_t now = ts.tv_sec, last = atomic_load(&g_stat_last);
    if (!last) { atomic_compare_exchange_strong(&g_stat_last, &last, now); return; }
    if (now - last < 10 || !atomic_compare_exchange_strong(&g_stat_last, &last, now)) return;
    uint64_t n[A32X_NSTATS], b[A32X_NSTATS];
    for (int i = 0; i < A32X_NSTATS; i++) { n[i] = atomic_exchange(&g_nstat[i], 0); b[i] = atomic_exchange(&g_bstat[i], 0); }
    tl_log_line("a32: last %llds: %llu Java strings (%llu KiB), %llu Java arrays (%llu KiB), %llu texture uploads (%llu KiB), "
                "%llu textures made, %llu deleted, %llu buffer uploads (%llu KiB), %llu GL errors", (long long)(now - last),
                (unsigned long long)n[A32X_JSTRING], (unsigned long long)(b[A32X_JSTRING] >> 10),
                (unsigned long long)n[A32X_JARRAY], (unsigned long long)(b[A32X_JARRAY] >> 10),
                (unsigned long long)n[A32X_TEXUPLOAD], (unsigned long long)(b[A32X_TEXUPLOAD] >> 10),
                (unsigned long long)b[A32X_TEXGEN], (unsigned long long)b[A32X_TEXDEL],
                (unsigned long long)n[A32X_BUFDATA], (unsigned long long)(b[A32X_BUFDATA] >> 10), (unsigned long long)n[A32X_GLERR]);
}

/* ------------------------------------------------------------------ GLES 1 and 2 */

/* Each GL entry point by its signature: the return ('v' none, 'i' int, 'b' boolean, 's' string), then one letter per
 * argument: i int or enum, f float (in a core register), p a guest pointer, a a vertex-array pointer (an offset when a
 * buffer is bound to GL_ARRAY_BUFFER), e an index pointer (an offset when one is bound to GL_ELEMENT_ARRAY_BUFFER).
 * On the host every int-class argument goes in x0-x7 (then the stack) and every float in s0-s7, in order, so one
 * prototype calls them all. */
typedef struct { const char *name, *sig; void *fn; bool missing; } glent;
/* The buffers bound to GL_ARRAY_BUFFER and GL_ELEMENT_ARRAY_BUFFER, as the driver has them now. They were kept per thread from
 * the game's glBindBuffer, but bindings belong to the context, not the thread: Lockdown hands its one context between threads
 * (JavaCallback_MakeCurrent / UnmakeCurrent), a deleted buffer unbinds itself, and a vertex array object brings its own index
 * buffer. A stale answer made a client-side vertex or index pointer an offset into a buffer (or the reverse): garbage triangles
 * for a frame. The driver keeps this state on the CPU, so asking is cheap. */
static uint32_t gl_bound(uint32_t pname)
{
    static void (*gi)(uint32_t, int32_t *);
    if (!gi) gi = (void (*)(uint32_t, int32_t *))tl_egl_resolve("glGetIntegerv");
    int32_t v = 0;
    if (gi) gi(pname, &v);
    return (uint32_t)v;
}
#define t_array_buf gl_bound(0x8894)   /* GL_ARRAY_BUFFER_BINDING */
#define t_elem_buf gl_bound(0x8895)    /* GL_ELEMENT_ARRAY_BUFFER_BINDING */

/* glMapBufferOES hands the game a guest block standing for the buffer (the driver's mapping is host memory the guest cannot
 * address) and glUnmapBufferOES uploads it. GL keeps a buffer's contents across a map, and games count on it: Score! maps its
 * vertex and index buffers again and again and appends after what it wrote last time. A fresh block each map turned everything
 * before the append point into garbage (the big stray triangles). So each mapped buffer keeps its block, a shadow of what the
 * buffer holds: the game's glBufferData and glBufferSubData on it update the shadow, and a buffer the shadow does not know yet
 * is read back from the driver once.
 * When every slot is taken, the one mapped longest ago makes room (never one the game has mapped now); its buffer is read
 * back if it is mapped again. Score! makes new vertex and index lists for every level and never deletes the old ones: after
 * about 25 levels the slots were gone, every new map failed, and the pitch, built through a map, was not drawn (black). */
typedef struct { uint32_t name, va, size, used; bool valid, mapped; } glshadow;
#define NSHADOW 1024
static glshadow g_shadow[NSHADOW];
static uint32_t g_shadow_clock;                               /* under g_shadow_lk; counts maps */
static pthread_mutex_t g_shadow_lk = PTHREAD_MUTEX_INITIALIZER;
static uint32_t bound_buf(uint32_t target) { return target == 0x8892 ? t_array_buf : target == 0x8893 ? t_elem_buf : 0; }
void a32x_free(uint32_t p);
uint32_t a32x_malloc(uint32_t n);
static void shadow_drop(glshadow *s) { if (s->va) a32x_free(s->va); memset(s, 0, sizeof(*s)); }
static glshadow *shadow_of(uint32_t name, bool make)          /* under g_shadow_lk */
{
    glshadow *fr = NULL, *old = NULL;
    for (int i = 0; i < NSHADOW; i++) {
        glshadow *s = &g_shadow[i];
        if (s->name == name) return s;
        if (!s->name) { if (!fr) fr = s; }
        else if (!s->mapped && (!old || g_shadow_clock - s->used > g_shadow_clock - old->used)) old = s;
    }
    if (!make) return NULL;
    if (!fr && old) {
        static atomic_int said;
        if (!atomic_exchange(&said, 1)) tl_log_line("a32: glMapBufferOES: %d buffers mapped so far and none deleted; the one mapped longest ago makes room from here on", NSHADOW);
        shadow_drop(old);
        fr = old;
    }
    if (fr) { memset(fr, 0, sizeof(*fr)); fr->name = name; }
    return fr;
}
/* the game's own glBufferData, glBufferSubData and glDeleteBuffers, before the driver gets them */
static void shadow_note(const char *name, a32dyn_cpu *c)
{
    pthread_mutex_lock(&g_shadow_lk);
    if (name[2] == 'D') {                                        /* glDeleteBuffers(n, names) */
        uint32_t n = c->r[0] > 4096 ? 4096 : c->r[0];
        for (uint32_t i = 0; i < n; i++) {
            uint32_t b = ld32(c->r[1] + 4 * i);
            glshadow *s = b ? shadow_of(b, false) : NULL;
            if (s) shadow_drop(s);
        }
    } else {
        uint32_t b = bound_buf(c->r[0]);
        glshadow *s = b ? shadow_of(b, false) : NULL;
        if (s && s->valid) {
            if (name[8] == 'D') {                                /* glBufferData(target, size, data, usage) */
                if (c->r[2] && c->r[1] == s->size) memcpy(H(s->va), H(c->r[2]), s->size);
                else s->valid = false;                           /* new size, or contents left undefined */
            } else {                                             /* glBufferSubData(target, offset, size, data) */
                if (c->r[3] && c->r[1] <= s->size && c->r[2] <= s->size - c->r[1]) memcpy(H(s->va) + c->r[1], H(c->r[3]), c->r[2]);
                else s->valid = false;
            }
        }
    }
    pthread_mutex_unlock(&g_shadow_lk);
}

typedef uint64_t (*glcall_fn)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                              float, float, float, float, float, float, float, float);

/* GL errors. After every call the driver's error flag is read; the first error of a kind (call and code) is logged with the
 * call's arguments, so a game that draws wrongly says which call the driver refused (Arkham Origins' missing text, Football
 * Heroes Online's patched textures). The error is kept for the game: its own glGetError returns it, as GL would. Calls Husk
 * makes for the game outside this function (shader source, ATC textures, mapped buffers) are seen at the next call. */
static _Thread_local uint32_t t_gl_err;
static uint32_t (*g_gl_geterr)(void);
static void gl_err_note(const glent *e, const a32dyn_cpu *c, uint32_t err)
{
    a32x_note(A32X_GLERR, 1);
    static struct { const glent *e; uint32_t err; } seen[96];
    static int nseen;
    static pthread_mutex_t lk = PTHREAD_MUTEX_INITIALIZER;
    pthread_mutex_lock(&lk);
    bool fresh = nseen < 96;
    for (int i = 0; i < nseen; i++) if (seen[i].e == e && seen[i].err == err) { fresh = false; break; }
    if (fresh) { seen[nseen].e = e; seen[nseen].err = err; nseen++; }
    pthread_mutex_unlock(&lk);
    if (!fresh) return;
    char args[160] = "";
    size_t l = 0;
    int nargs = (int)strlen(e->sig) - 1;
    for (int k = 0; k < nargs && k < 10 && l + 14 < sizeof(args); k++)
        l += (size_t)snprintf(args + l, sizeof(args) - l, "%s%#x", k ? ", " : "", ARG(c, k));
    const char *what = err == 0x500 ? "invalid enum" : err == 0x501 ? "invalid value" : err == 0x502 ? "invalid operation"
                     : err == 0x505 ? "out of memory" : err == 0x506 ? "invalid framebuffer operation" : "?";
    tl_log_line("gl: %s(%s) -> error 0x%x (%s), the first of its kind (or a call Husk made just before it)", e->name, args, err, what);
}
/* Shader compiles: a shader the driver refuses is logged with its errors and the lines they point at. A game that checks
 * the compile status itself never links the program, so the link log alone missed it. The source is kept from
 * glShaderSource until the compile. */
static struct { uint32_t sh; char *src; } g_shsrc[64];
static pthread_mutex_t g_shsrc_lk = PTHREAD_MUTEX_INITIALIZER;
static void shsrc_keep(uint32_t sh, char *src)                  /* takes src */
{
    pthread_mutex_lock(&g_shsrc_lk);
    int slot = -1;
    for (int i = 0; i < 64; i++) if (g_shsrc[i].sh == sh) { slot = i; break; }
    if (slot < 0) for (int i = 0; i < 64; i++) if (!g_shsrc[i].sh) { slot = i; break; }
    if (slot < 0) slot = (int)(sh % 64);
    free(g_shsrc[slot].src);
    g_shsrc[slot].sh = sh; g_shsrc[slot].src = src;
    pthread_mutex_unlock(&g_shsrc_lk);
}
static char *shsrc_take(uint32_t sh)
{
    char *r = NULL;
    pthread_mutex_lock(&g_shsrc_lk);
    for (int i = 0; i < 64; i++) if (g_shsrc[i].sh == sh) { r = g_shsrc[i].src; g_shsrc[i].sh = 0; g_shsrc[i].src = NULL; break; }
    pthread_mutex_unlock(&g_shsrc_lk);
    return r;
}
static void fragsh_note(uint32_t sh, bool frag);   /* below, with gl_shader_source */
static void gl_compiled(uint32_t sh)
{
    char *src = shsrc_take(sh);
    static void (*getiv)(uint32_t, uint32_t, int32_t *);
    static void (*getlog)(uint32_t, int32_t, int32_t *, char *);
    if (!getiv) getiv = (void (*)(uint32_t, uint32_t, int32_t *))tl_egl_resolve("glGetShaderiv");
    if (!getlog) getlog = (void (*)(uint32_t, int32_t, int32_t *, char *))tl_egl_resolve("glGetShaderInfoLog");
    int32_t ok = 1;
    if (getiv) getiv(sh, 0x8B81 /* GL_COMPILE_STATUS */, &ok);
    if (ok) { free(src); return; }
    static atomic_int said;
    if (atomic_fetch_add(&said, 1) >= 10) { free(src); return; }
    char log[1200] = "";
    int32_t n = 0;
    if (getlog) getlog(sh, (int32_t)sizeof(log) - 1, &n, log);
    for (char *q = log; *q; q++) if (*q == '\n' || *q == '\r') *q = ' ';
    tl_log_line("gl: shader %u did not compile: %s", sh, log);
    /* ANGLE writes "ERROR: 0:<line>: ..."; show those lines of the source */
    if (src) {
        int shown = 0;
        for (const char *q = strstr(log, "0:"); q && shown < 4; q = strstr(q + 2, "0:")) {
            int line = atoi(q + 2);
            if (line <= 0) continue;
            const char *p = src;
            for (int k = 1; k < line && p; k++) { p = strchr(p, '\n'); if (p) p++; }
            if (!p) continue;
            const char *end = strchr(p, '\n');
            int len = end ? (int)(end - p) : (int)strlen(p);
            tl_log_line("gl:   line %d: %.*s", line, len > 200 ? 200 : len, p);
            shown++;
        }
    }
    free(src);
}

static atomic_int g_fbo_made, g_fbo_deleted;   /* the game's glGenFramebuffers / glDeleteFramebuffers, for the log */
static void gl_call(a32dyn_cpu *c, void *data)
{
    glent *e = data;
    if (!e->fn && !e->missing) {
        e->fn = tl_egl_resolve(e->name);
        if (!e->fn) { e->missing = true; tl_log_line("a32: %s is not in the GL driver", e->name); }
    }
    if (!e->fn) { c->r[0] = 0; return; }
    bool geterr = e->sig[0] == 'i' && e->name[2] == 'G' && !strcmp(e->name, "glGetError");
    if (geterr && t_gl_err) { c->r[0] = t_gl_err; t_gl_err = 0; return; }
    /* Text is mostly single-channel textures (a font page, a glyph cache: alpha, luminance, red). The first few such uploads
     * and the driver's answer, for a game that shows no text (Arkham Origins). Format is argument 6 of both calls. */
    bool onech = false;
    if (e->name[2] == 'T' && (!strcmp(e->name, "glTexImage2D") || !strcmp(e->name, "glTexSubImage2D"))) {
        uint32_t f = ARG(c, 6);
        onech = f == 0x1906 || f == 0x1909 || f == 0x190A || f == 0x1903;
    }
    if (e->name[2] == 'T' && !strcmp(e->name, "glTexImage2D")) a32x_note(A32X_TEXUPLOAD, (uint64_t)ARG(c, 3) * ARG(c, 4) * 4);
    else if (e->name[2] == 'G' && !strcmp(e->name, "glGenTextures")) a32x_note(A32X_TEXGEN, c->r[0]);
    else if (e->name[2] == 'D' && !strcmp(e->name, "glDeleteTextures")) a32x_note(A32X_TEXDEL, c->r[0]);
    else if (e->name[2] == 'B' && !strcmp(e->name, "glBufferData")) { a32x_note(A32X_BUFDATA, c->r[1]); shadow_note(e->name, c); }
    else if (e->name[2] == 'B' && !strcmp(e->name, "glBufferSubData")) shadow_note(e->name, c);
    else if (e->name[2] == 'D' && !strcmp(e->name, "glDeleteBuffers")) shadow_note(e->name, c);
    uint64_t I[10] = { 0 };
    float Fv[8] = { 0 };
    int ni = 0, nf = 0, k = 0;
    for (const char *s = e->sig + 1; *s && ni < 10 && nf < 8; s++, k++) {
        uint32_t v = ARG(c, k);
        switch (*s) {
        case 'f': Fv[nf++] = F(v); break;
        case 'p': I[ni++] = (uint64_t)(uintptr_t)H(v); break;
        case 'a': I[ni++] = t_array_buf ? (uint64_t)v : (uint64_t)(uintptr_t)H(v); break;
        case 'e': I[ni++] = t_elem_buf ? (uint64_t)v : (uint64_t)(uintptr_t)H(v); break;
        default: I[ni++] = (uint64_t)(int64_t)(int32_t)v; break;
        }
    }
    uint64_t r = ((glcall_fn)e->fn)(I[0], I[1], I[2], I[3], I[4], I[5], I[6], I[7], I[8], I[9],
                                    Fv[0], Fv[1], Fv[2], Fv[3], Fv[4], Fv[5], Fv[6], Fv[7]);
    if (e->name[2] == 'T' || e->name[2] == 'C' || e->name[2] == 'G') {
        /* a texture upload: flushed when this thread shows no frames (a loading thread; husk-tl-egl.c) */
        if (!strcmp(e->name, "glTexImage2D") || !strcmp(e->name, "glTexSubImage2D") || !strcmp(e->name, "glCompressedTexImage2D")
            || !strcmp(e->name, "glCompressedTexSubImage2D") || !strcmp(e->name, "glGenerateMipmap")) {
            void tl_egl_after_upload(void);
            tl_egl_after_upload();
        }
    }
    uint32_t err = 0;
    if (!geterr) {
        if (!g_gl_geterr) g_gl_geterr = (uint32_t (*)(void))tl_egl_resolve("glGetError");
        if (g_gl_geterr && (err = g_gl_geterr()) != 0) {
            if (!t_gl_err) t_gl_err = err;
            gl_err_note(e, c, err);
        }
        if (e->name[2] == 'C' && !strcmp(e->name, "glCompileShader")) gl_compiled(c->r[0]);
        if (e->name[2] == 'C' && !strcmp(e->name, "glCreateShader")) fragsh_note((uint32_t)r, c->r[0] == 0x8B30 /* GL_FRAGMENT_SHADER */);
    }
    /* An incomplete framebuffer is no GL error, so the error log above never shows one. Score! draws each frame through its own
     * framebuffer and its pitch went black after a few levels until a restart: the first answers other than complete are
     * logged, with how many framebuffers and textures the game has made and deleted so far. */
    if (e->name[2] == 'C' && !strcmp(e->name, "glCheckFramebufferStatus") && (uint32_t)r != 0x8CD5 /* GL_FRAMEBUFFER_COMPLETE */) {
        static atomic_int said;
        if (atomic_fetch_add(&said, 1) < 8)
            tl_log_line("gl: glCheckFramebufferStatus(0x%x) -> 0x%x (not complete; framebuffers made %d, deleted %d)", ARG(c, 0), (uint32_t)r,
                        atomic_load(&g_fbo_made), atomic_load(&g_fbo_deleted));
    }
    if (e->name[2] == 'G' && !strcmp(e->name, "glGenFramebuffers")) atomic_fetch_add(&g_fbo_made, (int)ARG(c, 0));
    if (e->name[2] == 'D' && !strcmp(e->name, "glDeleteFramebuffers")) atomic_fetch_add(&g_fbo_deleted, (int)ARG(c, 0));
    if (onech) {
        static atomic_int said;
        if (atomic_fetch_add(&said, 1) < 6) {
            tl_log_line("gl: %s of a one-channel texture: internal format 0x%x, %dx%d, format 0x%x, type 0x%x, data %s -> error 0x%x",
                        e->name, e->name[5] == 'S' ? 0 : ARG(c, 2), (int32_t)ARG(c, 3 + (e->name[5] == 'S')),
                        (int32_t)ARG(c, 4 + (e->name[5] == 'S')), ARG(c, 6), ARG(c, 7), ARG(c, 8) ? "given" : "none", err);
        }
    }
    switch (e->sig[0]) {
    case 'i': c->r[0] = (uint32_t)r; break;
    case 'b': c->r[0] = (uint32_t)(r & 0xff); break;
    case 's': c->r[0] = gconst((const char *)(uintptr_t)r); break;
    default: break;
    }
}
/* glViewport and glScissor: moved to where the app's GL view sits in the window (husk-tl-dvm-android.c) */
bool husk_javaapp_gl_origin(int *x, int *y_from_bottom);
static void gl_at_view(a32dyn_cpu *c, void *data)
{
    int ox = 0, oy = 0;
    if (husk_javaapp_gl_origin(&ox, &oy) && (ox || oy)) {
        static atomic_int said;
        if (!atomic_exchange(&said, 1)) tl_log_line("a32: the game's GL view sits at +%d,+%d in the window; its viewport is moved there", ox, oy);
        c->r[0] += (uint32_t)ox;
        c->r[1] += (uint32_t)oy;
    }
    gl_call(c, data);
}
static glent g_bindbuf = { "glBindBuffer", "vii", NULL, false };
static void gl_bind_buffer(a32dyn_cpu *c, void *data)
{
    gl_call(c, data);
}
static glent g_shadersrc = { "glShaderSource", "v", NULL, false };
/* Fragment shaders by name (glCreateShader(GL_FRAGMENT_SHADER) in gl_call), for gl_shader_source */
static uint8_t g_fragsh[8192];
static void fragsh_note(uint32_t sh, bool frag)
{
    if (sh < 8 * sizeof(g_fragsh)) {
        if (frag) __atomic_fetch_or(&g_fragsh[sh >> 3], (uint8_t)(1u << (sh & 7)), __ATOMIC_RELAXED);
        else __atomic_fetch_and(&g_fragsh[sh >> 3], (uint8_t)~(1u << (sh & 7)), __ATOMIC_RELAXED);
    }
}
static bool fragsh_is(uint32_t sh) { return sh < 8 * sizeof(g_fragsh) && (__atomic_load_n(&g_fragsh[sh >> 3], __ATOMIC_RELAXED) >> (sh & 7)) & 1; }
static bool has_word(const char *s, const char *w)
{
    size_t n = strlen(w);
    for (const char *p = strstr(s, w); p; p = strstr(p + 1, w)) {
        char a = p > s ? p[-1] : ' ', b = p[n];
        bool ida = (a >= 'a' && a <= 'z') || (a >= 'A' && a <= 'Z') || (a >= '0' && a <= '9') || a == '_';
        bool idb = (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_';
        if (!ida && !idb) return true;
    }
    return false;
}
/* glShaderSource. GLSL ES 1.00 allows dFdx, dFdy and fwidth only after "#extension GL_OES_standard_derivatives : enable".
 * Adreno's and Mali's compilers took them without it, and games shipped so: Unreal Engine 3's Android shader builder writes the
 * directive on every platform but Android (ES2ShaderSourceFromKeys) while it still defines USE_DERIVATIVES when the driver
 * lists the extension. ANGLE refuses such a shader. Arkham Origins draws all its text with one (Scaleform's distance-field text,
 * TextDFA: smoothstep over DUDX = dFdx), so the program never built and no text showed. A fragment shader of ES 1.00 that
 * uses them without the directive gets it, after #version if there is one. The source is also kept for the compile log. */
static void gl_shader_source(a32dyn_cpu *c, void *data)
{
    glent *e = data;
    if (!e->fn && !e->missing) { e->fn = tl_egl_resolve(e->name); e->missing = !e->fn; }
    if (!e->fn) return;
    void (*fn)(uint32_t, int32_t, const char *const *, const int32_t *) = (void (*)(uint32_t, int32_t, const char *const *, const int32_t *))e->fn;
    uint32_t n = c->r[1] > 64 ? 64 : c->r[1];
    const char *src[64];
    for (uint32_t i = 0; i < n; i++) src[i] = S(ld32(c->r[2] + 4 * i));
    const int32_t *lens = c->r[3] ? (const int32_t *)(void *)H(c->r[3]) : NULL;
    size_t tot = 1;
    for (uint32_t i = 0; i < n; i++) if (src[i]) tot += lens && lens[i] >= 0 ? (size_t)lens[i] : strlen(src[i]);
    static const char ext[] = "#extension GL_OES_standard_derivatives : enable\n";
    char *all = tot < (1u << 22) ? malloc(tot + sizeof(ext)) : NULL;
    if (!all) { fn(c->r[0], (int32_t)n, src, lens); return; }
    size_t o = 0;
    for (uint32_t i = 0; i < n; i++) if (src[i]) {
        size_t k = lens && lens[i] >= 0 ? (size_t)lens[i] : strlen(src[i]);
        memcpy(all + o, src[i], k); o += k;
    }
    all[o] = 0;
    bool add = fragsh_is(c->r[0]) && !strstr(all, "GL_OES_standard_derivatives")
            && (has_word(all, "dFdx") || has_word(all, "dFdy") || has_word(all, "fwidth"));
    const char *p = all;
    while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') p++;
    if (add && !strncmp(p, "#version", 8)) {                    /* ES 3 shaders have them built in */
        const char *nl = strchr(p, '\n');
        if (nl && memmem(p, (size_t)(nl - p), "300", 3)) add = false;
        if (nl && memmem(p, (size_t)(nl - p), "310", 3)) add = false;
        if (nl && memmem(p, (size_t)(nl - p), "320", 3)) add = false;
    }
    if (add) {
        size_t at = 0;
        if (!strncmp(p, "#version", 8)) { const char *nl = strchr(p, '\n'); at = nl ? (size_t)(nl + 1 - all) : o; }
        memmove(all + at + sizeof(ext) - 1, all + at, o - at + 1);
        memcpy(all + at, ext, sizeof(ext) - 1);
        static atomic_int said;
        if (!atomic_exchange(&said, 1))
            tl_log_line("gl: a fragment shader uses dFdx/fwidth without enabling GL_OES_standard_derivatives (Android drivers took that): the directive is added");
        const char *one[1] = { all };
        fn(c->r[0], 1, one, NULL);
    } else fn(c->r[0], (int32_t)n, src, lens);
    shsrc_keep(c->r[0], all);
}

static glent g_gl[] = {
    /* GLES 1 */
    { "glActiveTexture", "vi" }, { "glAlphaFunc", "vif" }, { "glAlphaFuncx", "vii" }, { "glBindTexture", "vii" },
    { "glBlendFunc", "vii" }, { "glBufferData", "viipi" }, { "glBufferSubData", "viiip" }, { "glClear", "vi" },
    { "glClearColor", "vffff" }, { "glClearColorx", "viiii" }, { "glClearDepthf", "vf" }, { "glClearDepthx", "vi" },
    { "glClearStencil", "vi" }, { "glClientActiveTexture", "vi" }, { "glClipPlanef", "vip" }, { "glColor4f", "vffff" },
    { "glColor4ub", "viiii" }, { "glColor4x", "viiii" }, { "glColorMask", "viiii" }, { "glColorPointer", "viiia" },
    { "glCompressedTexImage2D", "viiiiiiip" }, { "glCompressedTexSubImage2D", "viiiiiiiip" },
    { "glCopyTexImage2D", "viiiiiiii" }, { "glCopyTexSubImage2D", "viiiiiiii" }, { "glCullFace", "vi" },
    { "glDeleteBuffers", "vip" }, { "glDeleteTextures", "vip" }, { "glDepthFunc", "vi" }, { "glDepthMask", "vi" },
    { "glDepthRangef", "vff" }, { "glDisable", "vi" }, { "glDisableClientState", "vi" }, { "glDrawArrays", "viii" },
    { "glDrawElements", "viiie" }, { "glEnable", "vi" }, { "glEnableClientState", "vi" }, { "glFinish", "v" },
    { "glFlush", "v" }, { "glFogf", "vif" }, { "glFogfv", "vip" }, { "glFogx", "vii" }, { "glFrontFace", "vi" },
    { "glFrustumf", "vffffff" }, { "glFrustumx", "viiiiii" }, { "glGenBuffers", "vip" }, { "glGenTextures", "vip" },
    { "glGetBooleanv", "vip" }, { "glGetError", "i" }, { "glGetFloatv", "vip" }, { "glGetIntegerv", "vip" },
    { "glGetString", "si" }, { "glGetTexParameteriv", "viip" }, { "glHint", "vii" }, { "glIsEnabled", "bi" },
    { "glIsTexture", "bi" }, { "glIsBuffer", "bi" }, { "glLightModelf", "vif" }, { "glLightModelfv", "vip" },
    { "glLightf", "viif" }, { "glLightfv", "viip" }, { "glLineWidth", "vf" }, { "glLoadIdentity", "v" },
    { "glLoadMatrixf", "vp" }, { "glLogicOp", "vi" }, { "glMaterialf", "viif" }, { "glMaterialfv", "viip" },
    { "glMatrixMode", "vi" }, { "glMultMatrixf", "vp" }, { "glMultiTexCoord4f", "viffff" }, { "glNormal3f", "vfff" },
    { "glNormalPointer", "viia" }, { "glOrthof", "vffffff" }, { "glOrthox", "viiiiii" }, { "glPixelStorei", "vii" },
    { "glPointParameterf", "vif" }, { "glPointParameterfv", "vip" }, { "glPointSize", "vf" },
    { "glPointSizePointerOES", "viia" }, { "glPolygonOffset", "vff" }, { "glPopMatrix", "v" }, { "glPushMatrix", "v" },
    { "glReadPixels", "viiiiiip" }, { "glRotatef", "vffff" }, { "glRotatex", "viiii" }, { "glSampleCoverage", "vfi" },
    { "glScalef", "vfff" }, { "glScalex", "viii" }, { "glScissor", "viiii" }, { "glShadeModel", "vi" },
    { "glStencilFunc", "viii" }, { "glStencilMask", "vi" }, { "glStencilOp", "viii" }, { "glTexCoordPointer", "viiia" },
    { "glTexEnvf", "viif" }, { "glTexEnvfv", "viip" }, { "glTexEnvi", "viii" }, { "glTexEnviv", "viip" },
    { "glTexEnvx", "viii" }, { "glTexImage2D", "viiiiiiiip" }, { "glTexParameterf", "viif" }, { "glTexParameterfv", "viip" },
    { "glTexParameteri", "viii" }, { "glTexParameteriv", "viip" }, { "glTexParameterx", "viii" },
    { "glTexSubImage2D", "viiiiiiiip" }, { "glTranslatef", "vfff" }, { "glTranslatex", "viii" },
    { "glVertexPointer", "viiia" }, { "glViewport", "viiii" },
    /* GLES 1 extensions */
    { "glBindFramebufferOES", "vii" }, { "glBindRenderbufferOES", "vii" }, { "glCheckFramebufferStatusOES", "ii" },
    { "glDeleteFramebuffersOES", "vip" }, { "glDeleteRenderbuffersOES", "vip" }, { "glFramebufferRenderbufferOES", "viiii" },
    { "glFramebufferTexture2DOES", "viiiii" }, { "glGenFramebuffersOES", "vip" }, { "glGenRenderbuffersOES", "vip" },
    { "glGenerateMipmapOES", "vi" }, { "glRenderbufferStorageOES", "viiii" }, { "glGetRenderbufferParameterivOES", "viip" },
    { "glBlendEquationOES", "vi" }, { "glBlendFuncSeparateOES", "viiii" }, { "glBlendEquationSeparateOES", "vii" },
    { "glDrawTexfOES", "vfffff" }, { "glDrawTexiOES", "viiiii" }, { "glBindVertexArrayOES", "vi" },
    { "glGenVertexArraysOES", "vip" }, { "glDeleteVertexArraysOES", "vip" }, { "glDiscardFramebufferEXT", "viip" },
    /* occlusion queries and NV's framebuffer blit / multisample: Unreal Engine 3 (Arkham Origins) uses them when the extension
     * list names them, and ANGLE's does; without these entries eglGetProcAddress gave it NULL */
    { "glGenQueriesEXT", "vip" }, { "glDeleteQueriesEXT", "vip" }, { "glIsQueryEXT", "bi" }, { "glBeginQueryEXT", "vii" },
    { "glEndQueryEXT", "vi" }, { "glGetQueryivEXT", "viip" }, { "glGetQueryObjectuivEXT", "viip" }, { "glGetQueryObjectivEXT", "viip" },
    { "glBlitFramebufferNV", "viiiiiiiiii" }, { "glRenderbufferStorageMultisampleNV", "viiiii" },
    /* GLES 2 */
    { "glAttachShader", "vii" }, { "glBindAttribLocation", "viip" }, { "glBindFramebuffer", "vii" },
    { "glBindRenderbuffer", "vii" }, { "glBlendColor", "vffff" }, { "glBlendEquation", "vi" },
    { "glBlendEquationSeparate", "vii" }, { "glBlendFuncSeparate", "viiii" }, { "glCheckFramebufferStatus", "ii" },
    { "glCompileShader", "vi" }, { "glCreateProgram", "i" }, { "glCreateShader", "ii" }, { "glDeleteFramebuffers", "vip" },
    { "glDeleteProgram", "vi" }, { "glDeleteRenderbuffers", "vip" }, { "glDeleteShader", "vi" }, { "glDetachShader", "vii" },
    { "glDisableVertexAttribArray", "vi" }, { "glEnableVertexAttribArray", "vi" }, { "glFramebufferRenderbuffer", "viiii" },
    { "glFramebufferTexture2D", "viiiii" }, { "glGenerateMipmap", "vi" }, { "glGenFramebuffers", "vip" },
    { "glGenRenderbuffers", "vip" }, { "glGetActiveAttrib", "viiipppp" }, { "glGetActiveUniform", "viiipppp" },
    { "glGetAttribLocation", "iip" }, { "glGetProgramiv", "viip" }, { "glGetProgramInfoLog", "viipp" },
    { "glGetShaderiv", "viip" }, { "glGetAttachedShaders", "viipp" }, { "glGetShaderInfoLog", "viipp" }, { "glGetUniformLocation", "iip" },
    { "glGetBufferParameteriv", "viip" }, { "glGetFramebufferAttachmentParameteriv", "viiip" },
    { "glGetShaderPrecisionFormat", "viipp" }, { "glGetVertexAttribiv", "viip" }, { "glIsProgram", "bi" },
    { "glIsShader", "bi" }, { "glIsFramebuffer", "bi" }, { "glLinkProgram", "vi" }, { "glReleaseShaderCompiler", "v" },
    { "glRenderbufferStorage", "viiii" }, { "glStencilFuncSeparate", "viiii" }, { "glStencilMaskSeparate", "vii" },
    { "glStencilOpSeparate", "viiii" }, { "glUniform1f", "vif" }, { "glUniform1fv", "viip" }, { "glUniform1i", "vii" },
    { "glUniform1iv", "viip" }, { "glUniform2f", "viff" }, { "glUniform2fv", "viip" }, { "glUniform2i", "viii" },
    { "glUniform2iv", "viip" }, { "glUniform3f", "vifff" }, { "glUniform3fv", "viip" }, { "glUniform3i", "viiii" },
    { "glUniform3iv", "viip" }, { "glUniform4f", "viffff" }, { "glUniform4fv", "viip" }, { "glUniform4i", "viiiii" },
    { "glUniform4iv", "viip" }, { "glUniformMatrix2fv", "viiip" }, { "glUniformMatrix3fv", "viiip" },
    { "glUniformMatrix4fv", "viiip" }, { "glUseProgram", "vi" }, { "glValidateProgram", "vi" },
    { "glVertexAttrib1f", "vif" }, { "glVertexAttrib2f", "viff" }, { "glVertexAttrib3f", "vifff" },
    { "glVertexAttrib4f", "viffff" }, { "glVertexAttrib4fv", "vip" }, { "glVertexAttribPointer", "viiiiia" },
    /* Haxe/OpenFL's lime-legacy (MinoMonsters 2): constant attributes and the get-backs it uses */
    { "glVertexAttrib1fv", "vip" }, { "glVertexAttrib2fv", "vip" }, { "glVertexAttrib3fv", "vip" },
    { "glGetRenderbufferParameteriv", "viip" }, { "glGetUniformfv", "viip" }, { "glGetUniformiv", "viip" },
    { "glGetShaderSource", "viipp" },
};

/* ------------------------------------------------------------------ data imports */

static uint32_t data_block(uint32_t n) { uint32_t p = tl_a32_alloc(n); if (p) memset(H(p), 0, n); return p; }
static uint32_t ctype_table(int kind)
{
    /* bionic's _tolower_tab_ / _toupper_tab_ point at 257 shorts (EOF first); _ctype_ at 257 flag bytes */
    uint32_t t = data_block(kind == 2 ? 260 : 520);
    if (!t) return 0;
    for (int i = -1; i < 256; i++) {
        if (kind == 2) {
            uint8_t f = 0;
            if (i >= 0 && i < 128) {
                if (isupper(i)) f |= 0x01;
                if (islower(i)) f |= 0x02;
                if (isdigit(i)) f |= 0x04;
                if (isspace(i)) f |= 0x08;
                if (ispunct(i)) f |= 0x10;
                if (iscntrl(i)) f |= 0x20;
                if (isxdigit(i) && !isdigit(i)) f |= 0x40;
                if (i == ' ') f |= 0x80;
            }
            H(t)[i + 1] = f;
        } else {
            int16_t v = (int16_t)(i < 0 ? -1 : kind == 0 ? tolower(i) : toupper(i));
            memcpy(H(t) + 2 * (i + 1), &v, 2);
        }
    }
    return t;
}
static uint32_t pointer_to(uint32_t target) { uint32_t p = data_block(4); if (p) st32(p, target); return p; }

uint32_t a32x_data(const char *name)
{
    static pthread_mutex_t lk = PTHREAD_MUTEX_INITIALIZER;
    static struct { char name[48]; uint32_t va; } made_[64];
    static int n;
    if (!name) return 0;
    pthread_mutex_lock(&lk);
    uint32_t va = 0;
    for (int i = 0; i < n; i++) if (!strcmp(made_[i].name, name)) { va = made_[i].va; break; }
    if (!va) {
        if (!strcmp(name, "__sF")) { va = data_block(3 * SF_SIZE); g_sF = va; }
        else if (!strcmp(name, "__stack_chk_guard")) { va = data_block(4); st32(va, 0x5AFE1234u); }
        else if (!strcmp(name, "_tolower_tab_")) va = pointer_to(ctype_table(0));
        else if (!strcmp(name, "_toupper_tab_")) va = pointer_to(ctype_table(1));
        else if (!strcmp(name, "_ctype_")) va = pointer_to(ctype_table(2));
        else if (!strncmp(name, "SL_IID_", 7)) {
            uint32_t guid = data_block(16);
            for (int i = 0; i < 16 && guid; i++) H(guid)[i] = (uint8_t)(name[7 + (i % 6)] + i);
            va = pointer_to(guid);
            if (guid && g_sl_niid < 48) { g_sl_iid[g_sl_niid].guid = guid; g_sl_iid[g_sl_niid].name = strdup(name); g_sl_niid++; }
        }
        else if (!strcmp(name, "environ")) va = pointer_to(data_block(8));
        else if (!strcmp(name, "__page_size") || !strcmp(name, "__system_page_size")) { va = data_block(4); st32(va, 4096); }
        if (va && n < 64) { snprintf(made_[n].name, sizeof(made_[n].name), "%s", name); made_[n].va = va; n++; }
    }
    pthread_mutex_unlock(&lk);
    return va;
}

/* ------------------------------------------------------------------ more of bionic: what Score! and Football Heroes asked for */

/* The CPU's features, as Linux tells a 32-bit process. OpenSSL reads them before probing (a probe of an instruction
 * that is not there needs a SIGILL handler, which guest code cannot have here). No ARMv8 crypto in HWCAP2. */
static void x_getauxval(a32dyn_cpu *c, void *d)
{
    switch (c->r[0]) {
    case 16:   /* AT_HWCAP: SWP HALF THUMB FAST_MULT VFP EDSP NEON VFPv3 TLS VFPD32 */
        c->r[0] = 1u | 2u | 4u | 16u | 64u | 128u | 4096u | 8192u | 32768u | (1u << 19); break;
    case 6: c->r[0] = 4096; break;    /* AT_PAGESZ */
    case 26: c->r[0] = 0; break;      /* AT_HWCAP2 */
    default: c->r[0] = 0; break;
    }
}
static void x_bsd_signal(a32dyn_cpu *c, void *d) { c->r[0] = 0; }   /* SIG_DFL was there before */
static void x_sigprocmask(a32dyn_cpu *c, void *d) { if (c->r[2]) st32(c->r[2], 0); c->r[0] = 0; }
F1(rintf, rintf) D1(rint, rint)
static void x_isfinite(a32dyn_cpu *c, void *d) { c->r[0] = isfinite(D(c->r[0], c->r[1])) ? 1 : 0; }
/* ---- for Football Heroes Online (libFootballHeroes.so + libc++_shared.so): math, integer helpers, text, C++ unwinding */
D1(acosh, acosh) D1(asinh, asinh) D1(atanh, atanh) D1(cbrt, cbrt) D1(erf, erf) D1(erfc, erfc) D1(expm1, expm1)
D1(lgamma, lgamma) D1(log1p, log1p) D1(logb, logb) D1(nearbyint, nearbyint) D1(tgamma, tgamma)
D2(nextafter, nextafter) D2(remainder, remainder) F2(nextafterf, nextafterf)
static void x_remquo(a32dyn_cpu *c, void *d)   /* remquo(double, double, int *) */
{
    int q = 0;
    double r = remquo(D(c->r[0], c->r[1]), D(c->r[2], c->r[3]), &q);
    uint32_t qp = ARG(c, 4);
    if (qp) st32(qp, (uint32_t)q);
    RD(c, r);
}
static void x_scalbn(a32dyn_cpu *c, void *d) { RD(c, scalbn(D(c->r[0], c->r[1]), (int)c->r[2])); }   /* scalbnl too: long double is double here */
static void x_llrint(a32dyn_cpu *c, void *d) { R64(c, (uint64_t)llrint(D(c->r[0], c->r[1]))); }
static void x_lrint(a32dyn_cpu *c, void *d) { c->r[0] = (uint32_t)(int32_t)lrint(D(c->r[0], c->r[1])); }
static void x_isnanf(a32dyn_cpu *c, void *d) { c->r[0] = isnan(F(c->r[0])) ? 1 : 0; }
static void x___signbit(a32dyn_cpu *c, void *d) { c->r[0] = signbit(D(c->r[0], c->r[1])) ? 1 : 0; }
static void x___fpclassifyd(a32dyn_cpu *c, void *d)   /* bionic's FP_* values, not Darwin's */
{
    switch (fpclassify(D(c->r[0], c->r[1]))) {
    case FP_INFINITE: c->r[0] = 0x01; break;
    case FP_NAN: c->r[0] = 0x02; break;
    case FP_NORMAL: c->r[0] = 0x04; break;
    case FP_SUBNORMAL: c->r[0] = 0x08; break;
    default: c->r[0] = 0x10; break;   /* FP_ZERO */
    }
}
static void x___modsi3(a32dyn_cpu *c, void *d) { int32_t a = (int32_t)c->r[0], b = (int32_t)c->r[1]; c->r[0] = b && !(b == -1 && a == INT32_MIN) ? (uint32_t)(a % b) : 0; }
static void x___umodsi3(a32dyn_cpu *c, void *d) { c->r[0] = c->r[1] ? c->r[0] % c->r[1] : 0; }
static void x___moddi3(a32dyn_cpu *c, void *d)
{
    int64_t a = (int64_t)(((uint64_t)c->r[1] << 32) | c->r[0]), b = (int64_t)(((uint64_t)c->r[3] << 32) | c->r[2]);
    R64(c, b && !(b == -1 && a == INT64_MIN) ? (uint64_t)(a % b) : 0);
}
static void x___umoddi3(a32dyn_cpu *c, void *d)
{
    uint64_t a = ((uint64_t)c->r[1] << 32) | c->r[0], b = ((uint64_t)c->r[3] << 32) | c->r[2];
    R64(c, b ? a % b : 0);
}
static void x_bcopy(a32dyn_cpu *c, void *d) { uint8_t *s = H(c->r[0]), *t = H(c->r[1]); if (s && t && c->r[2]) memmove(t, s, c->r[2]); }
static void x_isblank(a32dyn_cpu *c, void *d) { c->r[0] = c->r[0] == ' ' || c->r[0] == '\t'; }
static void x_fputwc(a32dyn_cpu *c, void *d)   /* a wide character to a stream, as UTF-8 */
{
    FILE *f = host_file(c->r[1]);
    uint32_t w = c->r[0];
    if (!f) { c->r[0] = 0xffffffffu; return; }
    char b[4]; int n;
    if (w < 0x80) { b[0] = (char)w; n = 1; }
    else if (w < 0x800) { b[0] = (char)(0xC0 | (w >> 6)); b[1] = (char)(0x80 | (w & 0x3F)); n = 2; }
    else if (w < 0x10000) { b[0] = (char)(0xE0 | (w >> 12)); b[1] = (char)(0x80 | ((w >> 6) & 0x3F)); b[2] = (char)(0x80 | (w & 0x3F)); n = 3; }
    else { b[0] = (char)(0xF0 | (w >> 18)); b[1] = (char)(0x80 | ((w >> 12) & 0x3F)); b[2] = (char)(0x80 | ((w >> 6) & 0x3F)); b[3] = (char)(0x80 | (w & 0x3F)); n = 4; }
    c->r[0] = fwrite(b, 1, (size_t)n, f) == (size_t)n ? w : 0xffffffffu;
}
static void x_vasprintf(a32dyn_cpu *c, void *d)   /* vasprintf(char **out, fmt, va_list) */
{
    a32x_args a; a32x_args_va(&a, c->r[2]);
    sbuf s = { 0 };
    a32_format(&s, S(c->r[1]), &a);
    uint32_t p = gstrdup(s.b ? s.b : "");
    st32(c->r[0], p);
    c->r[0] = p ? (uint32_t)s.n : 0xffffffffu;
    free(s.b);
}
static void x_inet_pton(a32dyn_cpu *c, void *d)   /* Linux AF_INET 2 / AF_INET6 10 */
{
    const char *s = S(c->r[1]);
    uint8_t *o = H(c->r[2]);
    int af = c->r[0] == 2 ? AF_INET : c->r[0] == 10 ? AF_INET6 : -1;
    if (af < 0) { set_errno(EAFNOSUPPORT); c->r[0] = 0xffffffffu; return; }
    c->r[0] = s && o ? (uint32_t)inet_pton(af, s, o) : 0;
}
static void x_gai_strerror(a32dyn_cpu *c, void *d) { (void)c->r[0]; c->r[0] = gconst("Name or service not known"); }
static void x_dl_unwind_find_exidx(a32dyn_cpu *c, void *d)   /* dl_unwind_find_exidx(pc, int *count) */
{
    uint32_t n = 0, t = tl_a32_find_exidx(c->r[0], &n);
    if (c->r[1]) st32(c->r[1], n);
    c->r[0] = t;
}

static void x_memmem(a32dyn_cpu *c, void *d)
{
    const uint8_t *h = H(c->r[0]), *n = H(c->r[2]);
    c->r[0] = h && (n || !c->r[3]) ? VA(memmem(h, c->r[1], n, c->r[3])) : 0;
}
static void x_gethostname(a32dyn_cpu *c, void *d)
{
    char *p = (char *)H(c->r[0]);
    if (p && c->r[1]) snprintf(p, c->r[1], "%s", "localhost");
    c->r[0] = 0;
}
static void x_chmod(a32dyn_cpu *c, void *d) { char b[1100]; const char *p = gpath(c->r[0], b, sizeof(b)); c->r[0] = p ? ret_errno(chmod(p, (mode_t)(c->r[1] & 07777))) : (uint32_t)-1; }
static void x_fchmod(a32dyn_cpu *c, void *d) { c->r[0] = ret_errno(fchmod((int)c->r[0], (mode_t)(c->r[1] & 07777))); }
static void x_ftruncate(a32dyn_cpu *c, void *d) { c->r[0] = ret_errno(ftruncate((int)c->r[0], (off_t)(int32_t)c->r[1])); }
static void x_utimes(a32dyn_cpu *c, void *d)
{
    char b[1100];
    const char *p = gpath(c->r[0], b, sizeof(b));
    struct timeval tv[2];
    if (c->r[1]) for (int i = 0; i < 2; i++) { tv[i].tv_sec = (int32_t)ld32(c->r[1] + 8u * (uint32_t)i); tv[i].tv_usec = (int32_t)ld32(c->r[1] + 8u * (uint32_t)i + 4); }
    c->r[0] = p ? ret_errno(utimes(p, c->r[1] ? tv : NULL)) : (uint32_t)-1;
}
/* mremap(old, old_size, new_size, flags): guest memory, so a bigger block and a copy */
static void x_mremap(a32dyn_cpu *c, void *d)
{
    uint32_t old = c->r[0], os = c->r[1], ns = c->r[2];
    if (!ns) { set_errno(EINVAL); c->r[0] = (uint32_t)-1; return; }
    if (ns <= os) { map_shrink(old, ns); c->r[0] = old; return; }
    if (!(c->r[3] & 1)) { set_errno(ENOMEM); c->r[0] = (uint32_t)-1; return; }   /* MREMAP_MAYMOVE not given */
    bool anon = true;
    uint32_t osr = (os + 4095u) & ~4095u;
    uint32_t n = map_take(old, osr < os ? os : osr, &anon);                      /* recorded: moved, and the old given back */
    bool file = n && !anon;
    uint32_t size = file ? ns : (ns + 4095u) & ~4095u;
    uint32_t p = file ? a32x_malloc(size) : anon_get(size);
    if (!p) {
        if (n) map_note(old, n, anon);
        set_errno(ENOMEM); c->r[0] = (uint32_t)-1; return;
    }
    memset(H(p), 0, size);
    if (H(old)) memcpy(H(p), H(old), os);
    map_note(p, size, !file);
    if (n) map_release(old, n, anon);
    c->r[0] = p;
}
static void x_fgetpos(a32dyn_cpu *c, void *d)
{
    FILE *f = host_file(c->r[0]);
    long pos = f ? ftell(f) : -1;
    if (pos < 0) { set_errno(f ? errno : EBADF); c->r[0] = (uint32_t)-1; return; }
    st32(c->r[1], (uint32_t)pos);
    c->r[0] = 0;
}
static void x_fsetpos(a32dyn_cpu *c, void *d)
{
    FILE *f = host_file(c->r[0]);
    c->r[0] = f ? ret_errno(fseek(f, (long)(int32_t)ld32(c->r[1]), SEEK_SET)) : (uint32_t)-1;
}
static void x_setlocale(a32dyn_cpu *c, void *d) { c->r[0] = gconst("C"); }
static void x_perror(a32dyn_cpu *c, void *d) { guest_log("perror", S(c->r[0]) ? S(c->r[0]) : ""); }
static void x_syslog(a32dyn_cpu *c, void *d)
{
    a32x_args a; a32x_args_regs(&a, c, 2);
    sbuf s = { 0 };
    a32_format(&s, S(c->r[1]), &a);
    guest_log("syslog", s.b);
    free(s.b);
}
static void x_null(a32dyn_cpu *c, void *d) { c->r[0] = 0; }
/* getpwuid: the app's own user, one fixed entry (bionic: name, passwd, uid, gid, dir, shell) */
static void x_getpwuid(a32dyn_cpu *c, void *d)
{
    static uint32_t pw;
    if (!pw && (pw = data_block(24))) {
        st32(pw, gconst("app")); st32(pw + 4, gconst("")); st32(pw + 8, 10100); st32(pw + 12, 10100);
        st32(pw + 16, gconst("/data/data/app")); st32(pw + 20, gconst("/system/bin/sh"));
    }
    c->r[0] = pw;
}
static void x_inet_ntop(a32dyn_cpu *c, void *d)
{
    int af = c->r[0] == 2 ? AF_INET : c->r[0] == 10 ? AF_INET6 : -1;
    const void *src = H(c->r[1]);
    char *dst = (char *)H(c->r[2]);
    c->r[0] = af >= 0 && src && dst && inet_ntop(af, src, dst, (socklen_t)c->r[3]) ? c->r[2] : 0;
    if (!c->r[0]) set_errno(af < 0 ? EAFNOSUPPORT : ENOSPC);
}
/* recvmsg(fd, msghdr, flags): bionic's 32-bit msghdr is name, namelen, iov, iovlen, control, controllen, flags */
static void x_recvmsg(a32dyn_cpu *c, void *d)
{
    uint32_t m = c->r[1];
    uint32_t iov = ld32(m + 8), n = ld32(m + 12);
    if (n > 64) n = 64;
    struct iovec hv[64];
    for (uint32_t i = 0; i < n; i++) { hv[i].iov_base = H(ld32(iov + 8u * i)); hv[i].iov_len = ld32(iov + 8u * i + 4); }
    struct sockaddr_storage ss; struct msghdr hm;
    memset(&hm, 0, sizeof(hm));
    hm.msg_iov = hv; hm.msg_iovlen = (int)n;
    if (ld32(m)) { hm.msg_name = &ss; hm.msg_namelen = sizeof(ss); }
    long r = recvmsg((int)c->r[0], &hm, msg_flags(c->r[2]));
    if (r >= 0) {
        if (ld32(m)) { uint32_t lenva = m + 4; guest_sockaddr((struct sockaddr *)&ss, ld32(m), lenva); }
        st32(m + 20, 0);   /* no ancillary data */
        st32(m + 24, 0);
    }
    c->r[0] = ret_errno(r);
}
/* sem_timedwait(sem, abstime): waits until the absolute CLOCK_REALTIME deadline (32-bit timespec) */
static void x_sem_timedwait(a32dyn_cpu *c, void *d)
{
    hsem *s = make(c->r[0], new_sem);
    if (!s) { c->r[0] = 0; return; }
    struct timespec ts = { (time_t)(int32_t)ld32(c->r[1]), (long)(int32_t)ld32(c->r[1] + 4) };
    int rc = 0;
    pthread_mutex_lock(&s->m);
    while (!s->count && rc != ETIMEDOUT) rc = pthread_cond_timedwait(&s->cv, &s->m, &ts);
    bool got = s->count > 0;
    if (got) s->count--;
    pthread_mutex_unlock(&s->m);
    if (!got) { st32(errno_va(), 110); c->r[0] = (uint32_t)-1; return; }   /* Linux ETIMEDOUT */
    c->r[0] = 0;
}
/* getaddrinfo, IPv4 answers in bionic's 32-bit addrinfo (flags family socktype protocol addrlen canonname addr next) */
bool tl_net_blocked_host(const char *host);     /* husk-tl-bionic-net.c */
static void x_getaddrinfo(a32dyn_cpu *c, void *d)
{
    const char *node = S(c->r[0]), *serv = S(c->r[1]);
    if (tl_net_blocked_host(node)) { c->r[0] = (uint32_t)-2; return; }       /* EAI_NONAME, at once */
    struct addrinfo hints, *res = NULL;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family = AF_INET;
    if (c->r[2]) {
        uint32_t h = c->r[2];
        hints.ai_flags = (int)(ld32(h) & 0x7);   /* AI_PASSIVE AI_CANONNAME AI_NUMERICHOST: the same bits */
        if (ld32(h + 4) == 10) { c->r[0] = (uint32_t)-6; return; }   /* IPv6 only: EAI_FAMILY */
        hints.ai_socktype = (int)ld32(h + 8);
        hints.ai_protocol = (int)ld32(h + 12);
    }
    int rc = getaddrinfo(node, serv, &hints, &res);
    if (rc || !res) { c->r[0] = (uint32_t)(rc == EAI_NONAME || !res ? -2 : rc == EAI_AGAIN ? -3 : -4); if (res) freeaddrinfo(res); return; }
    uint32_t first = 0, prev = 0;
    for (struct addrinfo *a = res; a; a = a->ai_next) {
        if (a->ai_family != AF_INET) continue;
        uint32_t g = a32x_malloc(32 + 16);
        if (!g) break;
        memset(H(g), 0, 48);
        const struct sockaddr_in *in = (const struct sockaddr_in *)a->ai_addr;
        uint32_t sa = g + 32;
        st16(sa, 2); memcpy(H(sa + 2), &in->sin_port, 2); memcpy(H(sa + 4), &in->sin_addr, 4);
        st32(g, (uint32_t)a->ai_flags); st32(g + 4, 2); st32(g + 8, (uint32_t)a->ai_socktype); st32(g + 12, (uint32_t)a->ai_protocol);
        st32(g + 16, 16); st32(g + 20, a->ai_canonname ? gstrdup(a->ai_canonname) : 0); st32(g + 24, sa);
        if (prev) st32(prev + 28, g); else first = g;
        prev = g;
    }
    freeaddrinfo(res);
    if (!first) { c->r[0] = (uint32_t)-2; return; }
    st32(c->r[3], first);
    c->r[0] = 0;
}
static void x_freeaddrinfo(a32dyn_cpu *c, void *d)
{
    for (uint32_t g = c->r[0], n; g; g = n) { n = ld32(g + 28); if (ld32(g + 20)) a32x_free(ld32(g + 20)); a32x_free(g); }
}
/* wide characters: bionic's wchar_t is 32 bits, as on iOS, so the host's functions work on guest memory in place */
static void x_wcslen(a32dyn_cpu *c, void *d) { const wchar_t *s = (const wchar_t *)(void *)H(c->r[0]); c->r[0] = s ? (uint32_t)wcslen(s) : 0; }
static void x_wcscmp(a32dyn_cpu *c, void *d)
{
    const wchar_t *a = (const wchar_t *)(void *)H(c->r[0]), *b = (const wchar_t *)(void *)H(c->r[1]);
    c->r[0] = a && b ? (uint32_t)wcscmp(a, b) : 0;
}
static void x_wcsncpy(a32dyn_cpu *c, void *d)
{
    wchar_t *a = (wchar_t *)(void *)H(c->r[0]); const wchar_t *b = (const wchar_t *)(void *)H(c->r[1]);
    if (a && b) wcsncpy(a, b, c->r[2]);
}
static void x_wmemcpy(a32dyn_cpu *c, void *d) { uint8_t *a = H(c->r[0]), *b = H(c->r[1]); if (a && b) memcpy(a, b, (size_t)c->r[2] * 4); }
static void x_wmemmove(a32dyn_cpu *c, void *d) { uint8_t *a = H(c->r[0]), *b = H(c->r[1]); if (a && b) memmove(a, b, (size_t)c->r[2] * 4); }
static void x_wmemset(a32dyn_cpu *c, void *d) { wchar_t *a = (wchar_t *)(void *)H(c->r[0]); if (a) wmemset(a, (wchar_t)c->r[1], c->r[2]); }
#define WC(nm) static void x_##nm(a32dyn_cpu *c, void *d) { c->r[0] = (uint32_t)nm((wint_t)c->r[0]); }
WC(iswalpha) WC(iswcntrl) WC(iswdigit) WC(iswprint) WC(iswpunct) WC(iswspace) WC(iswxdigit) WC(iswupper) WC(iswlower)
WC(towlower) WC(towupper)
#undef WC

/* glMapBufferOES / glUnmapBufferOES: the bound buffer's shadow (see glshadow above), kept from one map to the next. Write
 * access only, as GLES 1/2 offer; the whole block is uploaded at unmap. */
static void x_glMapBufferOES(a32dyn_cpu *c, void *d)
{
    static void (*getp)(uint32_t, uint32_t, int32_t *);
    static void *(*maprange)(uint32_t, intptr_t, intptr_t, uint32_t);
    static uint8_t (*unmap)(uint32_t);
    static bool looked;
    if (!looked) {
        looked = true;
        getp = (void (*)(uint32_t, uint32_t, int32_t *))tl_egl_resolve("glGetBufferParameteriv");
        /* read back: EXT_map_buffer_range works in the GLES 2 contexts these games make; the core call needs GLES 3 */
        if ((maprange = (void *(*)(uint32_t, intptr_t, intptr_t, uint32_t))tl_egl_resolve("glMapBufferRangeEXT")))
            unmap = (uint8_t (*)(uint32_t))tl_egl_resolve("glUnmapBufferOES");
        if (!maprange || !unmap) {
            maprange = (void *(*)(uint32_t, intptr_t, intptr_t, uint32_t))tl_egl_resolve("glMapBufferRange");
            unmap = (uint8_t (*)(uint32_t))tl_egl_resolve("glUnmapBuffer");
        }
    }
    uint32_t target = c->r[0], name = bound_buf(target), p = 0;
    int32_t size = 0;
    if (getp) getp(target, 0x8764, &size);   /* GL_BUFFER_SIZE */
    if (name && size > 0) {
        pthread_mutex_lock(&g_shadow_lk);
        glshadow *s = shadow_of(name, true);
        if (s) s->used = ++g_shadow_clock;
        if (s && s->size != (uint32_t)size) {
            if (s->va) a32x_free(s->va);
            s->va = a32x_malloc((uint32_t)size);
            s->size = s->va ? (uint32_t)size : 0;
            s->valid = false;
        }
        if (s && s->va && !s->valid) {
            void *h = maprange && unmap ? maprange(target, 0, size, 0x0001 /* GL_MAP_READ_BIT */) : NULL;
            if (h) { memcpy(H(s->va), h, (size_t)size); unmap(target); }
            else {
                memset(H(s->va), 0, (size_t)size);
                static atomic_int said;
                if (atomic_fetch_add(&said, 1) < 3) tl_log_line("a32: glMapBufferOES: buffer %u (%d bytes) could not be read back; it starts as zeros", name, size);
            }
            s->valid = true;
        }
        if (s && s->va) { s->mapped = true; p = s->va; }
        pthread_mutex_unlock(&g_shadow_lk);
        if (!s) {
            static atomic_int full;
            if (!atomic_exchange(&full, 1)) tl_log_line("a32: glMapBufferOES: more than %d buffers mapped at once; mapping fails", NSHADOW);
        }
    }
    c->r[0] = p;
}
static void x_glUnmapBufferOES(a32dyn_cpu *c, void *d)
{
    static void (*sub)(uint32_t, intptr_t, intptr_t, const void *);
    if (!sub) sub = (void (*)(uint32_t, intptr_t, intptr_t, const void *))tl_egl_resolve("glBufferSubData");
    uint32_t name = bound_buf(c->r[0]), va = 0, size = 0;
    pthread_mutex_lock(&g_shadow_lk);
    glshadow *s = name ? shadow_of(name, false) : NULL;
    if (s && s->mapped) { va = s->va; size = s->size; s->mapped = false; }
    pthread_mutex_unlock(&g_shadow_lk);
    if (va && sub) sub(c->r[0], 0, (intptr_t)size, H(va));
    c->r[0] = va ? 1 : 0;
}

/* ------------------------------------------------------------------ NDK: input queue, events, configuration, assets, window */

/* Husk's own (husk-tl-bionic-ndk.c), on host handles: the queue and events of a NativeActivity, filled by tl_inq_touch */
#define HOSTFN(T, name) ((T)tl_bionic_find(name))
#define HP(v) tl_a32_hostptr(v)
static void x_AInputQueue_attachLooper(a32dyn_cpu *c, void *d)
{
    void (*f)(void *, void *, int, void *, void *) = HOSTFN(void (*)(void *, void *, int, void *, void *), "AInputQueue_attachLooper");
    if (f) f(HP(c->r[0]), HP(c->r[1]), (int)c->r[2], NULL, (void *)(uintptr_t)ARG(c, 4));   /* the glue's callback is NULL; data comes back from pollAll */
}
static void x_AInputQueue_detachLooper(a32dyn_cpu *c, void *d) { void (*f)(void *) = HOSTFN(void (*)(void *), "AInputQueue_detachLooper"); if (f) f(HP(c->r[0])); }
static void x_AInputQueue_hasEvents(a32dyn_cpu *c, void *d) { int32_t (*f)(void *) = HOSTFN(int32_t (*)(void *), "AInputQueue_hasEvents"); c->r[0] = f ? (uint32_t)f(HP(c->r[0])) : 0; }
/* What a NativeActivity game does with the input it is given, every 10 s that has some: events taken from the queue,
 * how many were touches going down and up, and how many the game finished as handled. A game that seems not to react
 * (Football Heroes Online at "punch") shows here whether the touches reach it and whether it takes them. */
static _Atomic unsigned g_in_got, g_in_down, g_in_up, g_in_moves, g_in_handled, g_in_finished;
static _Atomic int64_t g_in_last;
static void input_note(void)
{
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    int64_t now = ts.tv_sec, last = atomic_load(&g_in_last);
    if (!last) { atomic_compare_exchange_strong(&g_in_last, &last, now); return; }
    if (now - last < 10 || !atomic_compare_exchange_strong(&g_in_last, &last, now)) return;
    unsigned got = atomic_exchange(&g_in_got, 0), dn = atomic_exchange(&g_in_down, 0), up = atomic_exchange(&g_in_up, 0);
    unsigned mv = atomic_exchange(&g_in_moves, 0), hd = atomic_exchange(&g_in_handled, 0), fin = atomic_exchange(&g_in_finished, 0);
    if (got || fin)
        tl_log_line("a32: input, last %llds: %u events given to the game (%u touches down, %u up, %u moves), %u finished, %u of them as handled",
                    (long long)(now - last), got, dn, up, mv, fin, hd);
}
static void x_AInputQueue_getEvent(a32dyn_cpu *c, void *d)
{
    int32_t (*f)(void *, void **) = HOSTFN(int32_t (*)(void *, void **), "AInputQueue_getEvent");
    void *e = NULL;
    int32_t r = f ? f(HP(c->r[0]), &e) : -1;
    if (e && r >= 0) {
        int32_t (*ty)(void *) = HOSTFN(int32_t (*)(void *), "AInputEvent_getType");
        int32_t (*ac)(void *) = HOSTFN(int32_t (*)(void *), "AMotionEvent_getAction");
        atomic_fetch_add(&g_in_got, 1);
        if (ty && ty(e) == 2 && ac) {   /* AINPUT_EVENT_TYPE_MOTION */
            int a = ac(e) & 0xff;
            if (a == 0 || a == 5) atomic_fetch_add(&g_in_down, 1);        /* DOWN, POINTER_DOWN */
            else if (a == 1 || a == 6) atomic_fetch_add(&g_in_up, 1);     /* UP, POINTER_UP */
            else if (a == 2) atomic_fetch_add(&g_in_moves, 1);
        }
    }
    input_note();
    st32(c->r[1], e ? tl_a32_intern_host(e) : 0);
    c->r[0] = (uint32_t)r;
}
static void x_AInputQueue_finishEvent(a32dyn_cpu *c, void *d)
{
    void (*f)(void *, void *, int) = HOSTFN(void (*)(void *, void *, int), "AInputQueue_finishEvent");
    void *e = HP(c->r[1]);
    if (e) { atomic_fetch_add(&g_in_finished, 1); if (c->r[2]) atomic_fetch_add(&g_in_handled, 1); }
    if (f && e) f(HP(c->r[0]), e, (int)c->r[2]);
    if (e) tl_a32_forget_host(c->r[1]);
}
#define EV_I32(nm) static void x_##nm(a32dyn_cpu *c, void *d) { int32_t (*f)(void *) = HOSTFN(int32_t (*)(void *), #nm); void *e = HP(c->r[0]); c->r[0] = f && e ? (uint32_t)f(e) : 0; }
EV_I32(AInputEvent_getType) EV_I32(AInputEvent_getSource) EV_I32(AInputEvent_getDeviceId) EV_I32(AMotionEvent_getAction)
EV_I32(AMotionEvent_getFlags) EV_I32(AMotionEvent_getMetaState) EV_I32(AMotionEvent_getButtonState) EV_I32(AKeyEvent_getAction)
EV_I32(AKeyEvent_getKeyCode) EV_I32(AKeyEvent_getMetaState) EV_I32(AKeyEvent_getFlags) EV_I32(AKeyEvent_getRepeatCount)
#undef EV_I32
static void x_AMotionEvent_getPointerCount(a32dyn_cpu *c, void *d) { size_t (*f)(void *) = HOSTFN(size_t (*)(void *), "AMotionEvent_getPointerCount"); void *e = HP(c->r[0]); c->r[0] = f && e ? (uint32_t)f(e) : 0; }
static void x_AMotionEvent_getPointerId(a32dyn_cpu *c, void *d) { int32_t (*f)(void *, size_t) = HOSTFN(int32_t (*)(void *, size_t), "AMotionEvent_getPointerId"); void *e = HP(c->r[0]); c->r[0] = f && e ? (uint32_t)f(e, c->r[1]) : 0; }
#define EV_F(nm) static void x_##nm(a32dyn_cpu *c, void *d) { float (*f)(void *, size_t) = HOSTFN(float (*)(void *, size_t), #nm); void *e = HP(c->r[0]); c->r[0] = FB(f && e ? f(e, c->r[1]) : 0.0f); }
EV_F(AMotionEvent_getX) EV_F(AMotionEvent_getY) EV_F(AMotionEvent_getRawX) EV_F(AMotionEvent_getRawY) EV_F(AMotionEvent_getPressure) EV_F(AMotionEvent_getSize)
#undef EV_F
static void x_AMotionEvent_getAxisValue(a32dyn_cpu *c, void *d) { float (*f)(void *, int32_t, size_t) = HOSTFN(float (*)(void *, int32_t, size_t), "AMotionEvent_getAxisValue"); void *e = HP(c->r[0]); c->r[0] = FB(f && e ? f(e, (int32_t)c->r[1], c->r[2]) : 0.0f); }
static void x_AMotionEvent_getEventTime(a32dyn_cpu *c, void *d) { int64_t (*f)(void *) = HOSTFN(int64_t (*)(void *), "AMotionEvent_getEventTime"); void *e = HP(c->r[0]); R64(c, f && e ? (uint64_t)f(e) : 0); }
static void x_AMotionEvent_getHistorySize(a32dyn_cpu *c, void *d) { size_t (*f)(void *) = HOSTFN(size_t (*)(void *), "AMotionEvent_getHistorySize"); void *e = HP(c->r[0]); c->r[0] = f && e ? (uint32_t)f(e) : 0; }
static void x_AMotionEvent_getHistoricalAxisValue(a32dyn_cpu *c, void *d)
{
    float (*f)(void *, int32_t, size_t, size_t) = HOSTFN(float (*)(void *, int32_t, size_t, size_t), "AMotionEvent_getHistoricalAxisValue");
    void *e = HP(c->r[0]);
    c->r[0] = FB(f && e ? f(e, (int32_t)c->r[1], c->r[2], c->r[3]) : 0.0f);
}

static void x_AConfiguration_new(a32dyn_cpu *c, void *d) { void *(*f)(void) = HOSTFN(void *(*)(void), "AConfiguration_new"); c->r[0] = tl_a32_intern_host(f ? f() : NULL); }
static void x_AConfiguration_delete(a32dyn_cpu *c, void *d) { void (*f)(void *) = HOSTFN(void (*)(void *), "AConfiguration_delete"); void *h = HP(c->r[0]); if (f && h) f(h); if (h) tl_a32_forget_host(c->r[0]); }
static void x_AConfiguration_fromAssetManager(a32dyn_cpu *c, void *d) { void (*f)(void *, void *) = HOSTFN(void (*)(void *, void *), "AConfiguration_fromAssetManager"); if (f && HP(c->r[0])) f(HP(c->r[0]), HP(c->r[1])); }
static void x_AConfiguration_getLanguage(a32dyn_cpu *c, void *d) { void (*f)(void *, char *) = HOSTFN(void (*)(void *, char *), "AConfiguration_getLanguage"); char *o = (char *)H(c->r[1]); if (o) { o[0] = 'e'; o[1] = 'n'; if (f && HP(c->r[0])) f(HP(c->r[0]), o); } }
static void x_AConfiguration_getCountry(a32dyn_cpu *c, void *d) { void (*f)(void *, char *) = HOSTFN(void (*)(void *, char *), "AConfiguration_getCountry"); char *o = (char *)H(c->r[1]); if (o) { o[0] = 'U'; o[1] = 'S'; if (f && HP(c->r[0])) f(HP(c->r[0]), o); } }

static void x_AAssetManager_openDir(a32dyn_cpu *c, void *d) { void *(*f)(void *, const char *) = HOSTFN(void *(*)(void *, const char *), "AAssetManager_openDir"); c->r[0] = tl_a32_intern_host(f && S(c->r[1]) ? f(HP(c->r[0]), S(c->r[1])) : NULL); }
static void x_AAssetDir_getNextFileName(a32dyn_cpu *c, void *d) { const char *(*f)(void *) = HOSTFN(const char *(*)(void *), "AAssetDir_getNextFileName"); void *h = HP(c->r[0]); const char *n = f && h ? f(h) : NULL; c->r[0] = n ? gconst(n) : 0; }
static void x_AAssetDir_rewind(a32dyn_cpu *c, void *d) { void (*f)(void *) = HOSTFN(void (*)(void *), "AAssetDir_rewind"); void *h = HP(c->r[0]); if (f && h) f(h); }
static void x_AAssetDir_close(a32dyn_cpu *c, void *d) { void (*f)(void *) = HOSTFN(void (*)(void *), "AAssetDir_close"); void *h = HP(c->r[0]); if (f && h) f(h); if (h) tl_a32_forget_host(c->r[0]); }
static void x_AAsset_seek(a32dyn_cpu *c, void *d) { long (*f)(void *, long, int) = HOSTFN(long (*)(void *, long, int), "AAsset_seek"); void *h = HP(c->r[0]); c->r[0] = f && h ? (uint32_t)f(h, (long)(int32_t)c->r[1], (int)c->r[2]) : (uint32_t)-1; }
static void x_AAsset_getRemainingLength(a32dyn_cpu *c, void *d) { long (*f)(void *) = HOSTFN(long (*)(void *), "AAsset_getRemainingLength"); void *h = HP(c->r[0]); c->r[0] = f && h ? (uint32_t)f(h) : 0; }
/* A compressed asset has no descriptor on Android (-1), and games then fall back to reading it as a stream. Score!'s
 * fallback (CXGSFile_Android under CXGSFile_Buffered, fed by its async read thread) never delivers the data under Husk:
 * all eight fonts fail before their textures, the current font stays NULL and every text measurement jumps through
 * page 0. So for a 32-bit game a compressed asset gets a descriptor too: its inflated bytes, written once to a file in
 * the temporary folder (named by a hash of the bytes), offset 0. The game then maps it like a stored asset, which the
 * PC harness shows parses all of Score!'s fonts. */
static int asset_temp_fd(void *h, long *len)
{
    const void *(*buf)(void *) = HOSTFN(const void *(*)(void *), "AAsset_getBuffer");
    long (*ln)(void *) = HOSTFN(long (*)(void *), "AAsset_getLength");
    const uint8_t *p = buf ? (const uint8_t *)buf(h) : NULL;
    long n = ln ? ln(h) : -1;
    if (!p || n <= 0) return -1;
    uint64_t hash = 1469598103934665603ull;
    for (long i = 0; i < n; i++) hash = (hash ^ p[i]) * 1099511628211ull;
    const char *dir = getenv("TMPDIR");
    if (!dir || !*dir) dir = getenv("TMP");
    if (!dir || !*dir) dir = "/tmp";
    char path[1024];
    snprintf(path, sizeof(path), "%s/husk-a32-asset-%016llx-%ld", dir, (unsigned long long)hash, n);
#ifndef O_BINARY
#define O_BINARY 0
#endif
    struct stat sb;
    if (stat(path, &sb) != 0 || (long)sb.st_size != n) {
        char tmp[1100]; snprintf(tmp, sizeof(tmp), "%s.%d", path, (int)getpid());
        int w = open(tmp, O_WRONLY | O_CREAT | O_TRUNC | O_BINARY, 0600);
        if (w < 0) return -1;
        long done = 0;
        while (done < n) { long k = (long)write(w, p + done, (size_t)(n - done)); if (k <= 0) break; done += k; }
        close(w);
        if (done != n || rename(tmp, path) != 0) { unlink(tmp); return -1; }
    }
    *len = n;
    return open(path, O_RDONLY | O_BINARY);
}
static void x_AAsset_openFileDescriptor(a32dyn_cpu *c, void *d)
{
    int (*f)(void *, long *, long *) = HOSTFN(int (*)(void *, long *, long *), "AAsset_openFileDescriptor");
    void *h = HP(c->r[0]);
    long st = 0, ln = 0;
    int fd = f && h ? f(h, &st, &ln) : -1;
    if (fd < 0 && h) {
        fd = asset_temp_fd(h, &ln); st = 0;
        static _Atomic int said;
        if (fd >= 0 && atomic_fetch_add(&said, 1) < 4) tl_log_line("a32: compressed asset given a descriptor on its inflated copy (%ld bytes)", ln);
    }
    if (fd >= 0) { st32(c->r[1], (uint32_t)st); st32(c->r[2], (uint32_t)ln); }
    c->r[0] = (uint32_t)fd;
}
int tl_nwindow_width(void *window);
int tl_nwindow_height(void *window);
bool tl_javaapp_window_area(int *x, int *y, int *w, int *h) __attribute__((weak));
/* the window's size; a NativeActivity's is the app's area inside the screen's insets (husk-tl-dvm-android.c) */
static void x_ANativeWindow_getWidth(a32dyn_cpu *c, void *d)
{
    int w;
    c->r[0] = tl_javaapp_window_area && c->r[0] && tl_javaapp_window_area(NULL, NULL, &w, NULL) ? (uint32_t)w : (uint32_t)tl_nwindow_width(HP(c->r[0]));
}
static void x_ANativeWindow_getHeight(a32dyn_cpu *c, void *d)
{
    int h;
    c->r[0] = tl_javaapp_window_area && c->r[0] && tl_javaapp_window_area(NULL, NULL, NULL, &h) ? (uint32_t)h : (uint32_t)tl_nwindow_height(HP(c->r[0]));
}
#undef HOSTFN
#undef HP

/* ------------------------------------------------------------------ for armeabi games built with gnustl and boost (Cartoon Wars: Blade, Flick Tennis) */

/* funopen(cookie, read, write, seek, close): a FILE over the game's own functions. Cartoon Wars opens every asset this
 * way (android_fopen: funopen over AAsset_read / AAsset_seek / AAsset_close), so without it the game opens nothing. The
 * host's funopen calls these, and they call the game's with a guest buffer. bionic's fpos_t is 32 bits. */
#if defined(__APPLE__)
typedef struct { uint32_t cookie, rd, wr, sk, cl, buf; } gfun;
#define GFUN_BUF 32768u
static int gfun_read(void *u, char *b, int n)
{
    gfun *g = u;
    if (!g->rd) { errno = EBADF; return -1; }
    if (n <= 0) return 0;
    uint32_t want = (uint32_t)n < GFUN_BUF ? (uint32_t)n : GFUN_BUF;
    int32_t r = tl_a32_call(g->rd, g->cookie, g->buf, want, 0);
    if (r > 0) memcpy(b, H(g->buf), (size_t)(r > (int32_t)want ? (int32_t)want : r));
    return r < 0 ? -1 : (r > (int32_t)want ? (int)want : r);
}
static int gfun_write(void *u, const char *b, int n)
{
    gfun *g = u;
    if (!g->wr) { errno = EBADF; return -1; }
    int done = 0;
    while (done < n) {
        uint32_t k = (uint32_t)(n - done) < GFUN_BUF ? (uint32_t)(n - done) : GFUN_BUF;
        memcpy(H(g->buf), b + done, k);
        int32_t r = tl_a32_call(g->wr, g->cookie, g->buf, k, 0);
        if (r <= 0) return done ? done : -1;
        done += r;
    }
    return done;
}
static fpos_t gfun_seek(void *u, fpos_t off, int whence)
{
    gfun *g = u;
    if (!g->sk) { errno = ESPIPE; return -1; }
    return (fpos_t)tl_a32_call(g->sk, g->cookie, (uint32_t)(int32_t)off, (uint32_t)whence, 0);
}
static int gfun_close(void *u)
{
    gfun *g = u;
    int r = g->cl ? (int)tl_a32_call(g->cl, g->cookie, 0, 0, 0) : 0;
    if (g->buf) a32x_free(g->buf);
    free(g);
    return r;
}
static void x_funopen(a32dyn_cpu *c, void *d)
{
    gfun *g = calloc(1, sizeof(*g));
    if (g) { g->cookie = c->r[0]; g->rd = c->r[1]; g->wr = c->r[2]; g->sk = c->r[3]; g->cl = ARG(c, 4); g->buf = a32x_malloc(GFUN_BUF); }
    FILE *f = g && g->buf ? funopen(g, g->rd ? gfun_read : NULL, g->wr ? gfun_write : NULL, gfun_seek, gfun_close) : NULL;
    if (!f) {
        if (g) { if (g->buf) a32x_free(g->buf); free(g); }
        set_errno(ENOMEM); c->r[0] = 0; return;
    }
    c->r[0] = guest_file(f);
}
#else
static void x_funopen(a32dyn_cpu *c, void *d) { set_errno(ENOSYS); c->r[0] = 0; }
#endif

/* syscall(): what gnustl and gabi++ ask the kernel for directly. futex() backs their C++ static-local guard
 * (__cxa_guard_acquire) and call_once: a wait on a word of guest memory, kept here in buckets by address. A woken
 * waiter re-checks the word, as futex callers do, so a wake of a neighbour in the same bucket is harmless. */
#define FUTEX_BUCKETS 64
static struct { pthread_mutex_t m; pthread_cond_t cv; int waiters; } g_futex[FUTEX_BUCKETS];
static pthread_once_t g_futex_once = PTHREAD_ONCE_INIT;
static void futex_init(void)
{
    for (int i = 0; i < FUTEX_BUCKETS; i++) { pthread_mutex_init(&g_futex[i].m, NULL); pthread_cond_init(&g_futex[i].cv, NULL); g_futex[i].waiters = 0; }
}
static uint32_t guest_futex(uint32_t addr, uint32_t op, uint32_t val, uint32_t tsva)
{
    pthread_once(&g_futex_once, futex_init);
    uint32_t *w = (uint32_t *)(void *)H(addr);
    int cmd = (int)(op & 0x7f);   /* FUTEX_PRIVATE_FLAG (128) and FUTEX_CLOCK_REALTIME (256) aside */
    if (!w || (addr & 3)) { set_errno(EINVAL); return (uint32_t)-1; }
    unsigned b = (addr >> 2) % FUTEX_BUCKETS;
    if (cmd == 0 || cmd == 9) {   /* FUTEX_WAIT (relative timeout), FUTEX_WAIT_BITSET (absolute) */
        struct timespec dl;
        bool timed = tsva != 0;
        if (timed) {
            struct timespec ts = { (time_t)(int32_t)ld32(tsva), (long)(int32_t)ld32(tsva + 4) }, now;
            clock_gettime(CLOCK_REALTIME, &now);
            if (cmd == 9) {
                if (op & 256) dl = ts;
                else {   /* an absolute CLOCK_MONOTONIC time: as much later on the real-time clock */
                    struct timespec mono; clock_gettime(CLOCK_MONOTONIC, &mono);
                    int64_t ns = ((int64_t)ts.tv_sec - mono.tv_sec) * 1000000000LL + (ts.tv_nsec - mono.tv_nsec);
                    if (ns < 0) ns = 0;
                    int64_t t = (int64_t)now.tv_sec * 1000000000LL + now.tv_nsec + ns;
                    dl.tv_sec = (time_t)(t / 1000000000LL); dl.tv_nsec = (long)(t % 1000000000LL);
                }
            } else {
                int64_t t = (int64_t)now.tv_sec * 1000000000LL + now.tv_nsec + (int64_t)ts.tv_sec * 1000000000LL + ts.tv_nsec;
                dl.tv_sec = (time_t)(t / 1000000000LL); dl.tv_nsec = (long)(t % 1000000000LL);
            }
        }
        pthread_mutex_lock(&g_futex[b].m);
        if (__atomic_load_n(w, __ATOMIC_SEQ_CST) != val) { pthread_mutex_unlock(&g_futex[b].m); set_errno(EAGAIN); return (uint32_t)-1; }
        g_futex[b].waiters++;
        int rc = timed ? pthread_cond_timedwait(&g_futex[b].cv, &g_futex[b].m, &dl) : pthread_cond_wait(&g_futex[b].cv, &g_futex[b].m);
        g_futex[b].waiters--;
        pthread_mutex_unlock(&g_futex[b].m);
        if (rc == ETIMEDOUT) { set_errno(ETIMEDOUT); return (uint32_t)-1; }
        return 0;
    }
    if (cmd == 1 || cmd == 10) {   /* FUTEX_WAKE, FUTEX_WAKE_BITSET */
        pthread_mutex_lock(&g_futex[b].m);
        int n = g_futex[b].waiters < (int)val ? g_futex[b].waiters : (int)val;
        if (g_futex[b].waiters) pthread_cond_broadcast(&g_futex[b].cv);
        pthread_mutex_unlock(&g_futex[b].m);
        return (uint32_t)n;
    }
    static atomic_int said;
    if (atomic_fetch_add(&said, 1) < 4) tl_log_line("a32: futex op %u not supported", op);
    set_errno(ENOSYS);
    return (uint32_t)-1;
}
static void x_syscall(a32dyn_cpu *c, void *d)
{
    uint32_t nr = c->r[0];
    switch (nr) {
    case 240: c->r[0] = guest_futex(c->r[1], c->r[2], c->r[3], ARG(c, 4)); return;   /* __NR_futex */
    case 224: x_gettid(c, d); return;                                                /* __NR_gettid */
    case 20: c->r[0] = (uint32_t)getpid(); return;                                   /* __NR_getpid */
    case 158: sched_yield(); c->r[0] = 0; return;                                    /* __NR_sched_yield */
    case 263: {                                                                      /* __NR_clock_gettime */
        a32dyn_cpu t = *c; t.r[0] = c->r[1]; t.r[1] = c->r[2];
        x_clock_gettime(&t, d); c->r[0] = t.r[0]; return;
    }
    default: {
        static atomic_int said;
        if (atomic_fetch_add(&said, 1) < 8) tl_log_line("a32: syscall %u not supported", nr);
        set_errno(ENOSYS); c->r[0] = (uint32_t)-1; return;
    }
    }
}

/* writev / readv: bionic's iovec is { void *base; size_t len; }, 8 bytes */
static int host_iov(uint32_t iov, uint32_t n, struct iovec *hv)
{
    if (n > 64) n = 64;
    for (uint32_t i = 0; i < n; i++) {
        hv[i].iov_base = H(ld32(iov + 8u * i));
        hv[i].iov_len = hv[i].iov_base ? ld32(iov + 8u * i + 4) : 0;
    }
    return (int)n;
}
static void x_writev(a32dyn_cpu *c, void *d) { struct iovec hv[64]; int n = host_iov(c->r[1], c->r[2], hv); c->r[0] = ret_errno((long)writev((int)c->r[0], hv, n)); }
static void x_readv(a32dyn_cpu *c, void *d) { struct iovec hv[64]; int n = host_iov(c->r[1], c->r[2], hv); c->r[0] = ret_errno((long)readv((int)c->r[0], hv, n)); }
/* sendmsg(fd, msghdr, flags): bionic's msghdr is { name, namelen, iov, iovlen, control, controllen, flags }, 28 bytes.
 * Ancillary data (descriptor passing) is not carried. boost::asio sends this way. */
static void x_sendmsg(a32dyn_cpu *c, void *d)
{
    uint32_t m = c->r[1];
    struct iovec hv[64];
    int n = host_iov(ld32(m + 8), ld32(m + 12), hv);
    struct sockaddr_storage ss; socklen_t sl = 0;
    struct msghdr hm;
    memset(&hm, 0, sizeof(hm));
    hm.msg_iov = hv; hm.msg_iovlen = n;
    if (ld32(m) && !host_sockaddr(ld32(m), ld32(m + 4), &ss, &sl)) { hm.msg_name = &ss; hm.msg_namelen = sl; }
    c->r[0] = ret_errno((long)sendmsg((int)c->r[0], &hm, msg_flags(c->r[2])));
}

/* realpath(path, resolved): the path as the game sees it (its own folder is /data/data/app), with . and .. and repeated
 * slashes taken out, when the file is there. On failure resolved is left alone (Irrlicht reads it then). */
static void x_realpath(a32dyn_cpu *c, void *d)
{
    const char *in = S(c->r[0]);
    if (!in || !*in) { set_errno(in ? ENOENT : EINVAL); c->r[0] = 0; return; }
    char full[1100], out[1100], hb[1100];
    snprintf(full, sizeof(full), "%s%s", in[0] == '/' ? "" : "/data/data/app/", in);
    size_t on = 0;
    out[0] = 0;
    for (const char *p = full; *p;) {
        while (*p == '/') p++;
        if (!*p) break;
        const char *e = strchr(p, '/');
        size_t k = e ? (size_t)(e - p) : strlen(p);
        if (k == 1 && p[0] == '.') { }
        else if (k == 2 && p[0] == '.' && p[1] == '.') { while (on && out[on - 1] != '/') on--; if (on) on--; out[on] = 0; }
        else if (on + 1 + k < sizeof(out)) { out[on++] = '/'; memcpy(out + on, p, k); on += k; out[on] = 0; }
        p += k;
    }
    if (!on) { out[0] = '/'; out[1] = 0; on = 1; }
    const char *h = tl_path_resolve(out, hb, sizeof(hb));
    struct stat st;
    if (!h || stat(h, &st) != 0) { set_errno(h ? errno : ENOENT); c->r[0] = 0; return; }
    if (c->r[1]) { char *dst = (char *)H(c->r[1]); if (dst) memcpy(dst, out, on + 1); c->r[0] = c->r[1]; }
    else c->r[0] = gstrdup(out);
}

/* epoll, on kqueue. boost::asio's reactor (both games) is epoll: without it the io_service cannot even be made.
 * bionic's epoll_event on ARM is 16 bytes: uint32 events, then the 64-bit data at +8. The epoll descriptor is a kqueue
 * (a real descriptor, so close() works); data rides in each event's udata. Edge-triggered = EV_CLEAR, one-shot =
 * EV_ONESHOT. EPOLL_CTL_MOD removes both filters and adds what is asked again, which also re-arms an edge-triggered
 * descriptor that is still ready -- asio's interrupter relies on exactly that. */
#if defined(__APPLE__)
#include <sys/event.h>
#endif
static void x_epoll_create(a32dyn_cpu *c, void *d)
{
#if defined(__APPLE__)
    c->r[0] = ret_errno(kqueue());
#else
    set_errno(ENOSYS); c->r[0] = (uint32_t)-1;
#endif
}
static void x_epoll_ctl(a32dyn_cpu *c, void *d)   /* epoll_ctl(epfd, op, fd, struct epoll_event *) */
{
#if defined(__APPLE__)
    int kq = (int)c->r[0], op = (int)c->r[1], fd = (int)c->r[2];
    uint32_t ev = c->r[3], events = ev ? ld32(ev) : 0;
    uint64_t data = ev ? ((uint64_t)ld32(ev + 8) | ((uint64_t)ld32(ev + 12) << 32)) : 0;
    if (op < 1 || op > 3) { set_errno(EINVAL); c->r[0] = (uint32_t)-1; return; }
    if (op != 1) {   /* EPOLL_CTL_DEL (2), EPOLL_CTL_MOD (3): take both filters off (one may not be there) */
        struct kevent del;
        EV_SET(&del, fd, EVFILT_READ, EV_DELETE, 0, 0, NULL); kevent(kq, &del, 1, NULL, 0, NULL);
        EV_SET(&del, fd, EVFILT_WRITE, EV_DELETE, 0, 0, NULL); kevent(kq, &del, 1, NULL, 0, NULL);
        if (op == 2) { c->r[0] = 0; return; }
    }
    uint16_t fl = EV_ADD | EV_ENABLE;
    if (events & 0x80000000u) fl |= EV_CLEAR;     /* EPOLLET */
    if (events & 0x40000000u) fl |= EV_ONESHOT;   /* EPOLLONESHOT */
    struct kevent k[2];
    int n = 0;
    if (events & (0x001u | 0x002u | 0x2000u)) { EV_SET(&k[n], fd, EVFILT_READ, fl, 0, 0, (void *)(uintptr_t)data); n++; }   /* IN PRI RDHUP */
    if (events & 0x004u) { EV_SET(&k[n], fd, EVFILT_WRITE, fl, 0, 0, (void *)(uintptr_t)data); n++; }                     /* OUT */
    c->r[0] = n ? ret_errno(kevent(kq, k, n, NULL, 0, NULL)) : 0;
#else
    set_errno(ENOSYS); c->r[0] = (uint32_t)-1;
#endif
}
static void x_epoll_wait(a32dyn_cpu *c, void *d)   /* epoll_wait(epfd, events, max, timeout ms); epoll_pwait's mask is ignored */
{
#if defined(__APPLE__)
    int kq = (int)c->r[0], max = (int)c->r[2], tmo = (int)c->r[3];
    uint32_t out = c->r[1];
    if (max <= 0 || !H(out)) { set_errno(EINVAL); c->r[0] = (uint32_t)-1; return; }
    if (max > 128) max = 128;
    struct kevent kev[256];
    struct timespec ts, *pts = NULL;
    if (tmo >= 0) { ts.tv_sec = tmo / 1000; ts.tv_nsec = (long)(tmo % 1000) * 1000000L; pts = &ts; }
    int n = kevent(kq, NULL, 0, kev, max * 2, pts);
    if (n < 0) { c->r[0] = ret_errno(n); return; }
    uintptr_t ids[128];
    int m = 0;
    for (int i = 0; i < n; i++) {
        uint32_t e = 0;
        if (kev[i].flags & EV_ERROR) e |= 0x008u;   /* EPOLLERR */
        if (kev[i].filter == EVFILT_READ) {
            e |= 0x001u;
            if (kev[i].flags & EV_EOF) e |= 0x2000u | (kev[i].fflags ? 0x008u : 0);   /* RDHUP; ERR with a socket error */
        } else if (kev[i].filter == EVFILT_WRITE) {
            e |= 0x004u;
            if (kev[i].flags & EV_EOF) e |= 0x010u | (kev[i].fflags ? 0x008u : 0);    /* HUP */
        } else continue;
        /* one entry per descriptor: its read and write readiness together */
        int j = 0;
        while (j < m && ids[j] != kev[i].ident) j++;
        if (j == m) {
            if (m >= max) continue;
            ids[m++] = kev[i].ident;
            uint64_t data = (uint64_t)(uintptr_t)kev[i].udata;
            st32(out + 16u * (uint32_t)j, 0); st32(out + 16u * (uint32_t)j + 4, 0); st64(out + 16u * (uint32_t)j + 8, data);
        }
        st32(out + 16u * (uint32_t)j, ld32(out + 16u * (uint32_t)j) | e);
    }
    c->r[0] = (uint32_t)m;
#else
    set_errno(ENOSYS); c->r[0] = (uint32_t)-1;
#endif
}

/* wide characters and locales, the rest of what gnustl's <locale> and <iostream> import. bionic before Android 5 had
 * no locales: the "C" locale, collation is plain comparison. Multibyte text is taken as UTF-8 where it is UTF-8 and as
 * one character per byte where it is not; no shift state is kept between calls (bionic's mbstate_t is not the host's). */
static int utf8_dec(const uint8_t *s, size_t n, uint32_t *w)   /* bytes used; 0 at NUL; -2 when cut short */
{
    if (!n) return -2;
    uint8_t b = s[0];
    if (b < 0x80) { *w = b; return b ? 1 : 0; }
    int k = b >= 0xF0 && b < 0xF8 ? 4 : b >= 0xE0 ? 3 : b >= 0xC0 ? 2 : 0;
    if (!k) { *w = b; return 1; }
    if ((size_t)k > n) return -2;
    uint32_t v = b & (0x7F >> k);
    for (int i = 1; i < k; i++) { if ((s[i] & 0xC0) != 0x80) { *w = b; return 1; } v = (v << 6) | (s[i] & 0x3F); }
    *w = v;
    return k;
}
static int utf8_enc(uint32_t w, uint8_t *o)
{
    if (w < 0x80) { o[0] = (uint8_t)w; return 1; }
    if (w < 0x800) { o[0] = (uint8_t)(0xC0 | (w >> 6)); o[1] = (uint8_t)(0x80 | (w & 0x3F)); return 2; }
    if (w < 0x10000) { o[0] = (uint8_t)(0xE0 | (w >> 12)); o[1] = (uint8_t)(0x80 | ((w >> 6) & 0x3F)); o[2] = (uint8_t)(0x80 | (w & 0x3F)); return 3; }
    o[0] = (uint8_t)(0xF0 | ((w >> 18) & 7)); o[1] = (uint8_t)(0x80 | ((w >> 12) & 0x3F)); o[2] = (uint8_t)(0x80 | ((w >> 6) & 0x3F)); o[3] = (uint8_t)(0x80 | (w & 0x3F));
    return 4;
}
static void x_mbrtowc(a32dyn_cpu *c, void *d)   /* mbrtowc(wchar_t *pwc, const char *s, size_t n, mbstate_t *) */
{
    const uint8_t *s = H(c->r[1]);
    if (!s) { c->r[0] = 0; return; }
    uint32_t w = 0;
    int k = utf8_dec(s, c->r[2], &w);
    if (k == -2) { c->r[0] = (uint32_t)-2; return; }
    if (c->r[0]) st32(c->r[0], w);
    c->r[0] = (uint32_t)k;
}
static void x_wcrtomb(a32dyn_cpu *c, void *d)   /* wcrtomb(char *s, wchar_t w, mbstate_t *) */
{
    uint8_t *s = H(c->r[0]);
    if (!s) { c->r[0] = 1; return; }
    c->r[0] = (uint32_t)utf8_enc(c->r[1], s);
}
static void x_mbsrtowcs(a32dyn_cpu *c, void *d)   /* mbsrtowcs(wchar_t *dst, const char **src, size_t len, mbstate_t *) */
{
    uint32_t dst = c->r[0], srcp = c->r[1], len = c->r[2], sva = ld32(srcp);
    const uint8_t *s = H(sva);
    if (!s) { c->r[0] = 0; return; }
    uint32_t n = 0, i = 0;
    while (!dst || n < len) {
        uint32_t w = 0;
        int k = utf8_dec(s + i, 8, &w);
        if (k <= 0) { if (dst) { st32(dst + 4u * n, 0); st32(srcp, 0); } c->r[0] = n; return; }
        if (dst) st32(dst + 4u * n, w);
        n++; i += (uint32_t)k;
    }
    st32(srcp, sva + i);
    c->r[0] = n;
}
static void x_mbstowcs(a32dyn_cpu *c, void *d)   /* mbstowcs(wchar_t *dst, const char *src, size_t n): UTF-8, 4-byte wchar_t */
{
    uint32_t dst = c->r[0], len = c->r[2];
    const uint8_t *s = H(c->r[1]);
    if (!s) { c->r[0] = 0; return; }
    uint32_t n = 0, i = 0;
    while (!dst || n < len) {
        uint32_t w = 0;
        int k = utf8_dec(s + i, 8, &w);
        if (k <= 0) { if (dst && n < len) st32(dst + 4u * n, 0); break; }
        if (dst) st32(dst + 4u * n, w);
        n++; i += (uint32_t)k;
    }
    c->r[0] = n;
}
static void x_btowc(a32dyn_cpu *c, void *d) { int32_t b = (int32_t)c->r[0]; c->r[0] = b == -1 ? 0xFFFFFFFFu : (uint32_t)(uint8_t)b; }
static void x_wctob(a32dyn_cpu *c, void *d) { c->r[0] = c->r[0] < 0x100 ? c->r[0] : 0xFFFFFFFFu; }
static const char *const k_wctypes[] = { "", "alnum", "alpha", "blank", "cntrl", "digit", "graph", "lower", "print", "punct", "space", "upper", "xdigit" };
static void x_wctype(a32dyn_cpu *c, void *d)
{
    const char *n = S(c->r[0]);
    c->r[0] = 0;
    for (uint32_t i = 1; n && i < sizeof(k_wctypes) / sizeof(k_wctypes[0]); i++) if (!strcmp(n, k_wctypes[i])) { c->r[0] = i; break; }
}
static void x_iswctype(a32dyn_cpu *c, void *d)
{
    wint_t w = (wint_t)c->r[0];
    int r = 0;
    switch (c->r[1]) {
    case 1: r = iswalnum(w); break; case 2: r = iswalpha(w); break; case 3: r = iswblank(w); break;
    case 4: r = iswcntrl(w); break; case 5: r = iswdigit(w); break; case 6: r = iswgraph(w); break;
    case 7: r = iswlower(w); break; case 8: r = iswprint(w); break; case 9: r = iswpunct(w); break;
    case 10: r = iswspace(w); break; case 11: r = iswupper(w); break; case 12: r = iswxdigit(w); break;
    default: break;
    }
    c->r[0] = r != 0;
}
static void x_wcscpy(a32dyn_cpu *c, void *d) { wchar_t *a = (wchar_t *)(void *)H(c->r[0]); const wchar_t *b = (const wchar_t *)(void *)H(c->r[1]); if (a && b) wcscpy(a, b); }
static void x_wmemchr(a32dyn_cpu *c, void *d)
{
    const wchar_t *s = (const wchar_t *)(void *)H(c->r[0]);
    const wchar_t *p = s && c->r[2] ? wmemchr(s, (wchar_t)c->r[1], c->r[2]) : NULL;
    c->r[0] = VA(p);
}
static void x_wmemcmp(a32dyn_cpu *c, void *d)
{
    const wchar_t *a = (const wchar_t *)(void *)H(c->r[0]), *b = (const wchar_t *)(void *)H(c->r[1]);
    c->r[0] = a && b ? (uint32_t)wmemcmp(a, b, c->r[2]) : 0;
}
static void x_wcscoll(a32dyn_cpu *c, void *d) { x_wcscmp(c, d); }
static void x_strxfrm(a32dyn_cpu *c, void *d)   /* the "C" locale: the string itself */
{
    char *dst = (char *)H(c->r[0]); const char *src = S(c->r[1]);
    size_t len = src ? strlen(src) : 0;
    if (dst && src && c->r[2] > len) memcpy(dst, src, len + 1);
    c->r[0] = (uint32_t)len;
}
static void x_wcsxfrm(a32dyn_cpu *c, void *d)
{
    wchar_t *dst = (wchar_t *)(void *)H(c->r[0]); const wchar_t *src = (const wchar_t *)(void *)H(c->r[1]);
    size_t len = src ? wcslen(src) : 0;
    if (dst && src && c->r[2] > len) memcpy(dst, src, (len + 1) * 4);
    c->r[0] = (uint32_t)len;
}
static void x_getwc(a32dyn_cpu *c, void *d) { FILE *f = host_file(c->r[0]); c->r[0] = f ? (uint32_t)fgetwc(f) : 0xFFFFFFFFu; }
static void x_ungetwc(a32dyn_cpu *c, void *d) { FILE *f = host_file(c->r[1]); c->r[0] = f ? (uint32_t)ungetwc((wint_t)c->r[0], f) : 0xFFFFFFFFu; }
/* a wide format or result, narrowed or widened (formats are ASCII) */
static void narrow_w(uint32_t wva, char *o, size_t n)
{
    size_t i = 0;
    for (uint32_t w; i + 1 < n && wva && (w = ld32(wva + 4u * (uint32_t)i)) != 0; i++) o[i] = w < 0x80 ? (char)w : '?';
    o[i] = 0;
}
static void x_wcsftime(a32dyn_cpu *c, void *d)   /* wcsftime(wchar_t *s, size_t max, const wchar_t *fmt, const struct tm *) */
{
    char f[256], o[512];
    narrow_w(c->r[2], f, sizeof(f));
    struct tm t; get_tm(c->r[3], &t);
    size_t n = strftime(o, sizeof(o), f, &t);
    if (!c->r[0] || n + 1 > c->r[1]) { c->r[0] = 0; return; }
    for (size_t i = 0; i <= n; i++) st32(c->r[0] + 4u * (uint32_t)i, (uint8_t)o[i]);
    c->r[0] = (uint32_t)n;
}
static uint32_t wformat_to(uint32_t dst, uint32_t n, uint32_t wfmt, a32x_args *a)
{
    char f[512];
    narrow_w(wfmt, f, sizeof(f));
    sbuf s = { 0 };
    a32_format(&s, f, a);
    size_t len = s.n;
    if (dst && n) {
        size_t k = len < n - 1 ? len : n - 1;
        for (size_t i = 0; i < k; i++) st32(dst + 4u * (uint32_t)i, (uint8_t)s.b[i]);
        st32(dst + 4u * (uint32_t)k, 0);
    }
    free(s.b);
    return len >= n ? (uint32_t)-1 : (uint32_t)len;   /* swprintf: -1 when it did not fit */
}
static void x_swprintf(a32dyn_cpu *c, void *d) { a32x_args a; a32x_args_regs(&a, c, 3); c->r[0] = wformat_to(c->r[0], c->r[1], c->r[2], &a); }
static void x_vswprintf(a32dyn_cpu *c, void *d) { a32x_args a; a32x_args_va(&a, c->r[3]); c->r[0] = wformat_to(c->r[0], c->r[1], c->r[2], &a); }

/* the float and double classifiers bionic exports under more than one name */
static void x___isfinitef(a32dyn_cpu *c, void *d) { c->r[0] = isfinite(F(c->r[0])) ? 1 : 0; }
static void x___isinff(a32dyn_cpu *c, void *d) { c->r[0] = isinf(F(c->r[0])) ? 1 : 0; }
static void x___isinf(a32dyn_cpu *c, void *d) { c->r[0] = isinf(D(c->r[0], c->r[1])) ? 1 : 0; }
static void x___isnan(a32dyn_cpu *c, void *d) { c->r[0] = isnan(D(c->r[0], c->r[1])) ? 1 : 0; }
static void x___isnormalf(a32dyn_cpu *c, void *d) { c->r[0] = isnormal(F(c->r[0])) ? 1 : 0; }
static void x___isnormal(a32dyn_cpu *c, void *d) { c->r[0] = isnormal(D(c->r[0], c->r[1])) ? 1 : 0; }

/* gnustl's reference counts (its std::string is copy-on-write): __exchange_and_add returns the old value. A stub that
 * said 0 would free a shared string at the first release of any copy of it. */
static void x_gnu_exchange_and_add(a32dyn_cpu *c, void *d)
{
    int32_t *p = (int32_t *)(void *)H(c->r[0]);
    c->r[0] = p ? (uint32_t)__atomic_fetch_add(p, (int32_t)c->r[1], __ATOMIC_ACQ_REL) : 0;
}
static void x_gnu_atomic_add(a32dyn_cpu *c, void *d) { int32_t *p = (int32_t *)(void *)H(c->r[0]); if (p) __atomic_fetch_add(p, (int32_t)c->r[1], __ATOMIC_ACQ_REL); }

/* ------------------------------------------------------------------ Unreal Engine 3 games
 *
 * Batman: Arkham City Lockdown (2011, a char-string build for PowerVR) and Batman: Arkham Origins (2013, a wide-string
 * build for Adreno). The engine draws on a Java thread of its own with a context from Husk's EGL10, and its sound goes
 * through Java, so what it needs from here is small: a few libc functions, and its textures.
 *
 * An Android build of a UE3 game ships ONE texture family, cooked for one GPU maker: Lockdown's expansion file holds
 * CookedAndroid_PVRTC/, Origins' holds *_ATITC.tfc. The engine picks the files to open from GL_EXTENSIONS (S3TC first),
 * and a family it picked that is not in its data is a NULL read a few seconds in. So the extension list has to say what
 * the game's data is: the family is read from the names in the expansion file, the other families are hidden, and one
 * the iPhone's GPU cannot sample (ATC is Qualcomm's) is decoded as it is uploaded.
 */
bool tl_a32_ue3(void);                 /* husk-tl-arm32.c: a library named ...UnrealEngine3... is mapped */
const char *tl_ld_main_apk(void);      /* husk-tl-ld.c */

static void x_vscanf(a32dyn_cpu *c, void *d) { c->r[0] = (uint32_t)-1; }       /* stdin has nothing to read */
static void x_assert(a32dyn_cpu *c, void *d)                                  /* __assert(file, line, expression) */
{
    tl_log_line("a32: assertion failed: %s (%s:%u)", S(c->r[2]) ? S(c->r[2]) : "?", S(c->r[0]) ? S(c->r[0]) : "?", c->r[1]);
    tl_a32_abort_report(c->r);
    c->r[15] = tl_a32_sentinel();
}
/* pause() waits for a signal, and none comes: a second at a time, so "for (;;) pause();" costs nothing */
static void x_pause(a32dyn_cpu *c, void *d) { sleep(1); set_errno(EINTR); c->r[0] = (uint32_t)-1; }
static void x_umask(a32dyn_cpu *c, void *d) { c->r[0] = (uint32_t)umask((mode_t)(c->r[0] & 0777)); }
static void x_swbuf(a32dyn_cpu *c, void *d) { FILE *f = host_file(c->r[1]); c->r[0] = f ? (uint32_t)fputc((int)c->r[0], f) : (uint32_t)-1; }
static void x_sysinfo(a32dyn_cpu *c, void *d)   /* 32-bit struct sysinfo: 64 bytes */
{
    uint32_t p = c->r[0];
    if (!H(p)) { set_errno(EFAULT); c->r[0] = (uint32_t)-1; return; }
    memset(H(p), 0, 64);
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    st32(p, (uint32_t)ts.tv_sec);          /* uptime */
    st32(p + 16, 0xC0000000u);             /* totalram: 3 GiB, the most its 32 bits can say in bytes */
    st32(p + 20, 0x60000000u);             /* freeram */
    st16(p + 40, 200);                     /* procs */
    st32(p + 52, 1);                       /* mem_unit */
    c->r[0] = 0;
}
static void x_mkstemp(a32dyn_cpu *c, void *d)
{
    char b[1100], host[1100];
    const char *p = gpath(c->r[0], b, sizeof(b));
    char *g = (char *)H(c->r[0]);
    if (!p || !g) { set_errno(EINVAL); c->r[0] = (uint32_t)-1; return; }
    snprintf(host, sizeof(host), "%s", p);
    int fd = mkstemp(host);
    size_t hl = strlen(host), gl = strlen(g);
    if (fd >= 0 && hl >= 6 && gl >= 6) memcpy(g + gl - 6, host + hl - 6, 6);   /* the name it made, where the game reads it */
    c->r[0] = ret_errno(fd);
}
/* wide strings, by hand: Android's wchar_t is 32 bits whatever the host's is */
static void x_wcsstr(a32dyn_cpu *c, void *d)
{
    uint32_t a = c->r[0], b = c->r[1];
    if (!H(a) || !H(b)) { c->r[0] = 0; return; }
    for (;; a += 4) {
        uint32_t i = 0;
        while (ld32(b + i) && ld32(a + i) == ld32(b + i)) i += 4;
        if (!ld32(b + i)) { c->r[0] = a; return; }
        if (!ld32(a + i) || !ld32(a)) { c->r[0] = 0; return; }
    }
}
static void x_wcscat(a32dyn_cpu *c, void *d)
{
    uint32_t a = c->r[0], b = c->r[1];
    if (!H(a) || !H(b)) return;
    while (ld32(a)) a += 4;
    for (uint32_t w;; a += 4, b += 4) { w = ld32(b); st32(a, w); if (!w) break; }
}
static void x_wcschr(a32dyn_cpu *c, void *d)
{
    uint32_t a = c->r[0], ch = c->r[1];
    for (; H(a); a += 4) { uint32_t w = ld32(a); if (w == ch) { c->r[0] = a; return; } if (!w) break; }
    c->r[0] = 0;
}
static void x_wcsrchr(a32dyn_cpu *c, void *d)
{
    uint32_t a = c->r[0], ch = c->r[1], last = 0;
    for (; H(a); a += 4) { uint32_t w = ld32(a); if (w == ch) last = a; if (!w) break; }
    c->r[0] = last;
}
static void x_wcsncmp(a32dyn_cpu *c, void *d)
{
    uint32_t a = c->r[0], b = c->r[1], n = c->r[2];
    for (; n && H(a) && H(b); n--, a += 4, b += 4) {
        uint32_t x = ld32(a), y = ld32(b);
        if (x != y) { c->r[0] = x < y ? (uint32_t)-1 : 1; return; }
        if (!x) break;
    }
    c->r[0] = 0;
}
/* swscanf: the text and the format narrowed (both are ASCII where an engine parses numbers); a string conversion would be
 * stored narrow, which no caller seen so far asks for */
static void x_swscanf(a32dyn_cpu *c, void *d)
{
    char in[2048], f[512];
    narrow_w(c->r[0], in, sizeof(in)); narrow_w(c->r[1], f, sizeof(f));
    a32x_args a; a32x_args_regs(&a, c, 2);
    c->r[0] = (uint32_t)a32_scan(in, f, &a);
}

/* ---- which texture family the game's data holds: the names in its expansion file(s) say */
enum { TF_NONE = 0, TF_PVRTC, TF_ATC, TF_S3TC, TF_ETC, TF_N };
static const char *const tf_name[TF_N] = { "none", "PVRTC", "ATC", "S3TC", "ETC1" };
static size_t tf_count(const uint8_t *b, size_t n, const char *t)
{
    size_t k = strlen(t), hits = 0;
    for (size_t i = 0; i + k <= n; i++) if (b[i] == (uint8_t)t[0] && !memcmp(b + i, t, k)) { hits++; i += k - 1; }
    return hits;
}
static void tf_scan_file(const char *path, size_t hits[TF_N])
{
    FILE *f = fopen(path, "rb");
    if (!f) return;
    fseek(f, 0, SEEK_END);
    long size = ftell(f);
    /* a UE3 package index is at the start, a zip's directory at the end */
    long head = size < (6l << 20) ? size : (2l << 20), tail = size > head ? (size - head < (4l << 20) ? size - head : (4l << 20)) : 0;
    uint8_t *buf = size > 0 ? malloc((size_t)(head > tail ? head : tail)) : NULL;
    for (int part = 0; buf && part < 2; part++) {
        long n = part ? tail : head;
        if (n <= 0 || fseek(f, part ? size - tail : 0, SEEK_SET) != 0) continue;
        size_t got = fread(buf, 1, (size_t)n, f);
        hits[TF_PVRTC] += tf_count(buf, got, "PVRTC");
        hits[TF_ATC] += tf_count(buf, got, "ATITC");
        hits[TF_S3TC] += tf_count(buf, got, "_DXT");
        hits[TF_ETC] += tf_count(buf, got, "_ETC");
    }
    free(buf);
    fclose(f);
}
static void tf_scan_dir(const char *dir, int depth, size_t hits[TF_N])
{
    DIR *d = opendir(dir);
    if (!d) return;
    struct dirent *e;
    while ((e = readdir(d)) != NULL) {
        if (e->d_name[0] == '.') continue;
        char p[1400]; snprintf(p, sizeof(p), "%s/%s", dir, e->d_name);
        struct stat st;
        if (stat(p, &st) != 0) continue;
        size_t l = strlen(e->d_name);
        if (S_ISDIR(st.st_mode)) { if (depth > 0) tf_scan_dir(p, depth - 1, hits); }
        else if (l > 4 && !strcmp(e->d_name + l - 4, ".obb")) tf_scan_file(p, hits);
    }
    closedir(d);
}
static atomic_int g_ue3_fam = -1;
static char *g_ue3_ext;
/* a new game in the same session (husk-tl-arm32.c's reset): its data and its strings are its own */
void a32x_new_game(void) { atomic_store(&g_ue3_fam, -1); g_ue3_ext = NULL; atomic_store(&g_wide_user, false); atomic_store(&g_sl_quit_done, 0); }
static int ue3_family(void)
{
    int f = atomic_load(&g_ue3_fam);
    if (f >= 0) return f;
    size_t hits[TF_N] = { 0 };
    char root[1100];
    if (tl_path_resolve("/sdcard/Android/obb", root, sizeof(root))) tf_scan_dir(root, 2, hits);
    const char *apk = tl_ld_main_apk(), *slash = apk ? strrchr(apk, '/') : NULL;
    if (slash) { char beside[1100]; snprintf(beside, sizeof(beside), "%.*s/obb", (int)(slash - apk), apk); tf_scan_dir(beside, 1, hits); }
    size_t all = 0;
    int best = TF_NONE;
    for (int k = 1; k < TF_N; k++) { all += hits[k]; if (hits[k] > hits[best]) best = k; }
    if (best && hits[best] * 5 < all * 4) best = TF_NONE;        /* no clear answer: leave the list alone */
    tl_log_line("a32: Unreal Engine 3: the expansion file names say its textures are %s (PVRTC %zu, ATC %zu, S3TC %zu, ETC %zu)",
                tf_name[best], hits[TF_PVRTC], hits[TF_ATC], hits[TF_S3TC], hits[TF_ETC]);
    atomic_store(&g_ue3_fam, best);
    return best;
}

static bool ext_word(const char *list, const char *w)
{
    size_t k = strlen(w);
    for (const char *p = list; (p = strstr(p, w)) != NULL; p += k)
        if ((p == list || p[-1] == ' ') && (p[k] == ' ' || !p[k])) return true;
    return false;
}
static bool has_ci(const char *s, size_t n, const char *sub)
{
    size_t k = strlen(sub);
    for (size_t i = 0; i + k <= n; i++) { size_t j = 0; while (j < k && tolower((unsigned char)s[i + j]) == sub[j]) j++; if (j == k) return true; }
    return false;
}
/* GL_EXTENSIONS for a UE3 game: the driver's list with every texture family but the game's own taken out. The 2011 engine
 * (Lockdown) gets a short list of what a phone of its time had, which is all it was ever run against. The 2013 one (Arkham
 * Origins, ATC) gets, of the extensions it asks about by name, those an Adreno phone of 2013 (its target) said and the driver
 * has: ANGLE's list is ten times that, and Origins drew no text at all with it (Lockdown, on its short list, draws its text).
 * Left out although ANGLE has them: occlusion queries (on Metal, ANGLE's GPU queries are not to be trusted to answer: see
 * k_hidden_ext in husk-tl-egl.c; an engine that culls by them can lose whole objects), NV's multisample / blit and half-float
 * colour buffers (render paths no phone of its day took), desktop ARB/NV depth extensions, and OES_mapbuffer: the engine then
 * fills its per-frame vertex data (text is the part of a menu rebuilt every frame) with glBufferSubData, as Lockdown does,
 * not through the buffer shadows glMapBufferOES needs here (the Soccer Superstars lesson: text lost in a copy Husk makes). */
static const char *const k_ue3_2013[] = {
    "GL_EXT_discard_framebuffer", "GL_EXT_texture_filter_anisotropic", "GL_OES_depth_texture",
    "GL_OES_packed_depth_stencil", "GL_OES_standard_derivatives", "GL_OES_texture_half_float", "GL_OES_vertex_half_float",
    "GL_OES_rgb8_rgba8", "GL_OES_depth24", "GL_OES_element_index_uint", "GL_OES_texture_npot", "GL_EXT_texture_format_BGRA8888",
    "GL_OES_EGL_image",
};
static const char *ue3_extensions(const char *host)
{
    static pthread_mutex_t lk = PTHREAD_MUTEX_INITIALIZER;
    int fam = ue3_family();
    if (fam == TF_NONE || !host) return host;
    pthread_mutex_lock(&lk);
    if (!g_ue3_ext) {
        sbuf o = { 0 };
        if (fam == TF_PVRTC && !atomic_load(&g_wide_user)) {
            static const char *const keep[] = {
                "GL_OES_rgb8_rgba8", "GL_OES_depth24", "GL_OES_vertex_half_float", "GL_OES_texture_float", "GL_OES_texture_half_float",
                "GL_OES_element_index_uint", "GL_OES_compressed_ETC1_RGB8_texture", "GL_OES_EGL_image", "GL_OES_EGL_image_external",
                "GL_OES_depth_texture", "GL_OES_packed_depth_stencil", "GL_OES_texture_npot", "GL_EXT_texture_format_BGRA8888",
            };
            for (size_t i = 0; i < sizeof(keep) / sizeof(keep[0]); i++)
                if (ext_word(host, keep[i])) { if (o.n) sb_put(&o, " ", 1); sb_put(&o, keep[i], strlen(keep[i])); }
        } else if (fam == TF_ATC) {
            for (size_t i = 0; i < sizeof(k_ue3_2013) / sizeof(k_ue3_2013[0]); i++)
                if (ext_word(host, k_ue3_2013[i])) { if (o.n) sb_put(&o, " ", 1); sb_put(&o, k_ue3_2013[i], strlen(k_ue3_2013[i])); }
        } else {
            for (const char *p = host; *p; ) {
                while (*p == ' ') p++;
                size_t n = 0; while (p[n] && p[n] != ' ') n++;
                bool other = has_ci(p, n, "s3tc") || has_ci(p, n, "dxt") || has_ci(p, n, "pvrtc") || has_ci(p, n, "compressed_etc")
                          || has_ci(p, n, "atitc") || has_ci(p, n, "compressed_atc");
                bool own = (fam == TF_S3TC && (has_ci(p, n, "s3tc") || has_ci(p, n, "dxt"))) || (fam == TF_ETC && has_ci(p, n, "compressed_etc"));
                if (n && (!other || own)) { if (o.n) sb_put(&o, " ", 1); sb_put(&o, p, n); }
                p += n;
            }
        }
        const char *add = fam == TF_PVRTC ? " GL_IMG_texture_compression_pvrtc"
                        : fam == TF_ATC ? " GL_AMD_compressed_ATC_texture GL_ATI_texture_compression_atitc" : "";
        sb_put(&o, add, strlen(add));
        sb_put(&o, "", 1);
        g_ue3_ext = o.b;
        tl_log_line("a32: Unreal Engine 3: GL_EXTENSIONS given with %s as the only texture family (%zu characters; the driver's list has %zu)",
                    tf_name[fam], g_ue3_ext ? strlen(g_ue3_ext) : 0, strlen(host));
    }
    pthread_mutex_unlock(&lk);
    return g_ue3_ext ? g_ue3_ext : host;
}
static glent g_getstring = { "glGetString", "si", NULL, false };
static void gl_get_string(a32dyn_cpu *c, void *data)
{
    glent *e = data;
    if (c->r[0] != 0x1F03 || !tl_a32_ue3()) { gl_call(c, data); return; }
    if (!e->fn && !e->missing) { e->fn = tl_egl_resolve(e->name); e->missing = !e->fn; }
    const char *host = e->fn ? (const char *)((const uint8_t *(*)(uint32_t))e->fn)(0x1F03) : NULL;
    c->r[0] = host ? gconst(ue3_extensions(host)) : 0;
}

/* ---- ATC (Qualcomm), as S3TC blocks where the GPU takes them, else as RGBA8 */
static void unpack565(uint32_t c, int *r, int *g, int *b)
{
    *r = (int)((c >> 11) & 31) * 255 / 31; *g = (int)((c >> 5) & 63) * 255 / 63; *b = (int)(c & 31) * 255 / 31;
}
static uint32_t pack565(int r, int g, int b)
{
    r = r < 0 ? 0 : r > 255 ? 255 : r; g = g < 0 ? 0 : g > 255 ? 255 : g; b = b < 0 ? 0 : b > 255 ? 255 : b;
    return ((uint32_t)(r * 31 + 127) / 255 << 11) | ((uint32_t)(g * 63 + 127) / 255 << 5) | ((uint32_t)(b * 31 + 127) / 255);
}
/* an ATC colour block's four palette colours */
static void atc_palette(const uint8_t *blk, int pal[4][3])
{
    uint32_t c0 = (uint32_t)blk[0] | (uint32_t)blk[1] << 8, c1 = (uint32_t)blk[2] | (uint32_t)blk[3] << 8;
    int r0 = (int)((c0 >> 10) & 31) * 255 / 31, g0 = (int)((c0 >> 5) & 31) * 255 / 31, b0 = (int)(c0 & 31) * 255 / 31;
    int r1, g1, b1; unpack565(c1, &r1, &g1, &b1);
    if (!(c0 & 0x8000)) {
        pal[0][0] = r0; pal[0][1] = g0; pal[0][2] = b0;
        pal[3][0] = r1; pal[3][1] = g1; pal[3][2] = b1;
        for (int k = 0; k < 3; k++) { pal[1][k] = (2 * pal[0][k] + pal[3][k]) / 3; pal[2][k] = (pal[0][k] + 2 * pal[3][k]) / 3; }
    } else {
        pal[0][0] = pal[0][1] = pal[0][2] = 0;
        pal[2][0] = r0; pal[2][1] = g0; pal[2][2] = b0;
        pal[3][0] = r1; pal[3][1] = g1; pal[3][2] = b1;
        for (int k = 0; k < 3; k++) pal[1][k] = pal[2][k] - pal[3][k] / 4;
    }
}
/* one ATC colour block as a four-colour DXT1 block */
static void atc_to_dxt1(const uint8_t *in, uint8_t *out)
{
    int pal[4][3]; atc_palette(in, pal);
    uint32_t idx = (uint32_t)in[4] | (uint32_t)in[5] << 8 | (uint32_t)in[6] << 16 | (uint32_t)in[7] << 24;
    uint32_t e0, e1; int ep[2][3];
    if (!(in[1] & 0x80)) {       /* exact: the endpoints are ATC's */
        e0 = pack565(pal[0][0], pal[0][1], pal[0][2]); e1 = pack565(pal[3][0], pal[3][1], pal[3][2]);
    } else {                     /* refit: the darkest and the brightest palette entries in use */
        int lo = 0, hi = 0, lol = 1 << 30, hil = -1;
        for (int i = 0; i < 16; i++) {
            int k = (int)((idx >> (2 * i)) & 3), l = pal[k][0] * 3 + pal[k][1] * 6 + pal[k][2];
            if (l < lol) { lol = l; lo = k; }
            if (l > hil) { hil = l; hi = k; }
        }
        e0 = pack565(pal[hi][0], pal[hi][1], pal[hi][2]); e1 = pack565(pal[lo][0], pal[lo][1], pal[lo][2]);
    }
    if (e0 < e1) { uint32_t t = e0; e0 = e1; e1 = t; }
    unpack565(e0, &ep[0][0], &ep[0][1], &ep[0][2]); unpack565(e1, &ep[1][0], &ep[1][1], &ep[1][2]);
    int dp[4][3];
    for (int k = 0; k < 3; k++) { dp[0][k] = ep[0][k]; dp[1][k] = ep[1][k]; dp[2][k] = (2 * ep[0][k] + ep[1][k]) / 3; dp[3][k] = (ep[0][k] + 2 * ep[1][k]) / 3; }
    if (e0 == e1) { dp[2][0] = dp[0][0]; dp[2][1] = dp[0][1]; dp[2][2] = dp[0][2]; }      /* three-colour mode */
    uint32_t o = 0;
    for (int i = 0; i < 16; i++) {
        const int *c = pal[(idx >> (2 * i)) & 3];
        int best = 0, bd = 1 << 30;
        for (int j = 0; j < 4; j++) {
            if (e0 == e1 && j == 3) continue;                                             /* index 3 would be transparent black */
            int dr = c[0] - dp[j][0], dg = c[1] - dp[j][1], db = c[2] - dp[j][2], dd = dr * dr + dg * dg + db * db;
            if (dd < bd) { bd = dd; best = j; }
        }
        o |= (uint32_t)best << (2 * i);
    }
    out[0] = (uint8_t)e0; out[1] = (uint8_t)(e0 >> 8); out[2] = (uint8_t)e1; out[3] = (uint8_t)(e1 >> 8);
    out[4] = (uint8_t)o; out[5] = (uint8_t)(o >> 8); out[6] = (uint8_t)(o >> 16); out[7] = (uint8_t)(o >> 24);
}
static void atc_to_dxt(uint32_t fmt, const uint8_t *in, uint8_t *out, size_t blocks)
{
    for (size_t b = 0; b < blocks; b++) {
        if (fmt == 0x8C92) { atc_to_dxt1(in, out); in += 8; out += 8; }
        else { memcpy(out, in, 8); atc_to_dxt1(in + 8, out + 8); in += 16; out += 16; }   /* the alpha half is DXT3's / DXT5's, bit for bit */
    }
}
static void atc_to_rgba(uint32_t fmt, const uint8_t *in, uint8_t *out, int w, int h)
{
    for (int by = 0; by < h; by += 4) for (int bx = 0; bx < w; bx += 4) {
        const uint8_t *ab = in, *cb = fmt == 0x8C92 ? in : in + 8;
        in += fmt == 0x8C92 ? 8 : 16;
        int pal[4][3]; atc_palette(cb, pal);
        uint32_t idx = (uint32_t)cb[4] | (uint32_t)cb[5] << 8 | (uint32_t)cb[6] << 16 | (uint32_t)cb[7] << 24;
        int al[8] = { 0 }; uint32_t alo = 0, ahi = 0;
        if (fmt == 0x87EE) {
            int a0 = ab[0], a1 = ab[1]; al[0] = a0; al[1] = a1;
            if (a0 > a1) for (int k = 1; k < 7; k++) al[k + 1] = ((7 - k) * a0 + k * a1) / 7;
            else { for (int k = 1; k < 5; k++) al[k + 1] = ((5 - k) * a0 + k * a1) / 5; al[6] = 0; al[7] = 255; }
            alo = (uint32_t)ab[2] | (uint32_t)ab[3] << 8 | (uint32_t)ab[4] << 16; ahi = (uint32_t)ab[5] | (uint32_t)ab[6] << 8 | (uint32_t)ab[7] << 16;
        }
        for (int i = 0; i < 16; i++) {
            int x = bx + (i & 3), y = by + (i >> 2);
            if (x >= w || y >= h) continue;
            const int *c = pal[(idx >> (2 * i)) & 3];
            int a = 255;
            if (fmt == 0x8C93) a = ((ab[i >> 1] >> ((i & 1) * 4)) & 15) * 17;
            else if (fmt == 0x87EE) a = al[(i < 8 ? alo >> (3 * i) : ahi >> (3 * (i - 8))) & 7];
            uint8_t *o = out + ((size_t)y * (size_t)w + (size_t)x) * 4;
            for (int k = 0; k < 3; k++) o[k] = (uint8_t)(c[k] < 0 ? 0 : c[k] > 255 ? 255 : c[k]);
            o[3] = (uint8_t)a;
        }
    }
}

/* ---- PVRTC1 (4 and 2 bits a pixel, Morton order) as RGBA8, for a GPU without it or a size Metal refuses (not square) */
static uint32_t pvr_morton(uint32_t x, uint32_t y, uint32_t bw, uint32_t bh)
{
    uint32_t m = bw < bh ? bw : bh, r = 0, s = 0;
    for (uint32_t b = 1; b < m; b <<= 1, s += 2) { if (y & b) r |= 1u << s; if (x & b) r |= 1u << (s + 1); }
    uint32_t rest = (bw > bh ? x : y) & ~(m - 1);
    return r | rest * m;
}
static void pvr_colors(uint32_t w, int a[4], int b[4])
{
    uint32_t cb = w >> 16, ca = w & 0xFFFF;
    if (cb & 0x8000) { b[0] = (int)((cb >> 10) & 31); b[1] = (int)((cb >> 5) & 31); b[2] = (int)(cb & 31);
        b[0] = b[0] << 3 | b[0] >> 2; b[1] = b[1] << 3 | b[1] >> 2; b[2] = b[2] << 3 | b[2] >> 2; b[3] = 255; }
    else { b[0] = (int)((cb >> 8) & 15); b[1] = (int)((cb >> 4) & 15); b[2] = (int)(cb & 15); b[3] = (int)((cb >> 12) & 7);
        b[0] = b[0] << 4 | b[0]; b[1] = b[1] << 4 | b[1]; b[2] = b[2] << 4 | b[2]; b[3] = (b[3] << 5) | (b[3] << 2) | (b[3] >> 1); }
    if (ca & 0x8000) { a[0] = (int)((ca >> 10) & 31); a[1] = (int)((ca >> 5) & 31); a[2] = (int)((ca >> 1) & 15);
        a[0] = a[0] << 3 | a[0] >> 2; a[1] = a[1] << 3 | a[1] >> 2; a[2] = a[2] << 4 | a[2]; a[3] = 255; }
    else { a[0] = (int)((ca >> 8) & 15); a[1] = (int)((ca >> 4) & 15); a[2] = (int)((ca >> 1) & 7); a[3] = (int)((ca >> 12) & 7);
        a[0] = a[0] << 4 | a[0]; a[1] = a[1] << 4 | a[1]; a[2] = (a[2] << 5) | (a[2] << 2) | (a[2] >> 1); a[3] = (a[3] << 5) | (a[3] << 2) | (a[3] >> 1); }
}
static uint32_t pvr_word(const uint8_t *src, uint32_t i) { uint32_t v; memcpy(&v, src + 4 * (size_t)i, 4); return v; }
/* 2 bits a pixel: the weight (0..8) of a pixel that has a stored one */
static int pvr2_stored(const uint8_t *src, uint32_t bw, uint32_t bh, int x, int y)
{
    int tw = (int)bw * 8, th = (int)bh * 4;
    x = ((x % tw) + tw) % tw; y = ((y % th) + th) % th;
    uint32_t i = pvr_morton((uint32_t)x / 8, (uint32_t)y / 4, bw, bh) * 2, mod = pvr_word(src, i), cw = pvr_word(src, i + 1);
    uint32_t lx = (uint32_t)x & 7, ly = (uint32_t)y & 3;
    if (!(cw & 1)) return ((mod >> (ly * 8 + lx)) & 1) ? 8 : 0;
    if (mod & 1) { if (mod & (2u << 20)) mod |= 1u << 20; else mod &= ~(1u << 20); }
    if (mod & 2) mod |= 1; else mod &= ~1u;
    static const int t[4] = { 0, 3, 5, 8 };
    return t[(mod >> (2 * (ly * 4 + lx / 2))) & 3];
}
static void pvr_to_rgba(const uint8_t *src, uint8_t *dst, uint32_t W, uint32_t H_, bool bpp2)
{
    uint32_t bxw = bpp2 ? 8 : 4, bw = (W + bxw - 1) / bxw, bh = (H_ + 3) / 4;
    if (bw < 2) bw = 2;
    if (bh < 2) bh = 2;
    for (uint32_t y = 0; y < H_; y++) for (uint32_t x = 0; x < W; x++) {
        int px = (int)x - (int)bxw / 2, py = (int)y - 2;                    /* the four blocks whose colours surround this pixel */
        int bx0 = (px < 0 ? px - (int)bxw + 1 : px) / (int)bxw, by0 = (py < 0 ? py - 3 : py) / 4;
        int fx = px - bx0 * (int)bxw, fy = py - by0 * 4;
        int ca[4][4], cb[4][4];
        for (int j = 0; j < 4; j++) {
            uint32_t bx = (uint32_t)((bx0 + (j & 1)) + (int)bw) % bw, by = (uint32_t)((by0 + (j >> 1)) + (int)bh) % bh;
            pvr_colors(pvr_word(src, pvr_morton(bx, by, bw, bh) * 2 + 1), ca[j], cb[j]);
        }
        int A[4], B[4];
        for (int k = 0; k < 4; k++) {
            int t0 = ca[0][k] * ((int)bxw - fx) + ca[1][k] * fx, t1 = ca[2][k] * ((int)bxw - fx) + ca[3][k] * fx;
            A[k] = (t0 * (4 - fy) + t1 * fy) / (int)(bxw * 4);
            t0 = cb[0][k] * ((int)bxw - fx) + cb[1][k] * fx; t1 = cb[2][k] * ((int)bxw - fx) + cb[3][k] * fx;
            B[k] = (t0 * (4 - fy) + t1 * fy) / (int)(bxw * 4);
        }
        uint32_t mi = pvr_morton((x / bxw) % bw, (y / 4) % bh, bw, bh) * 2, mod = pvr_word(src, mi), cw = pvr_word(src, mi + 1);
        uint32_t lx = x % bxw, ly = y % 4;
        int punch = 0, m8;
        if (!bpp2) {
            uint32_t v = (mod >> (2 * (ly * 4 + lx))) & 3;
            if (cw & 1) { static const int t[4] = { 0, 4, 4, 8 }; m8 = t[v]; punch = v == 2; }
            else { static const int t[4] = { 0, 3, 5, 8 }; m8 = t[v]; }
        } else if (!(cw & 1) || !((lx ^ ly) & 1)) m8 = pvr2_stored(src, bw, bh, (int)x, (int)y);
        else {                                                              /* a gap of the checkerboard: its stored neighbours */
            int l = pvr2_stored(src, bw, bh, (int)x - 1, (int)y), r = pvr2_stored(src, bw, bh, (int)x + 1, (int)y);
            int u = pvr2_stored(src, bw, bh, (int)x, (int)y - 1), dn = pvr2_stored(src, bw, bh, (int)x, (int)y + 1);
            if (!(mod & 1)) m8 = (l + r + u + dn + 2) / 4;
            else if (mod & (1u << 20)) m8 = (u + dn + 1) / 2;
            else m8 = (l + r + 1) / 2;
        }
        uint8_t *o = dst + ((size_t)y * W + x) * 4;
        for (int k = 0; k < 4; k++) { int v = (A[k] * (8 - m8) + B[k] * m8) / 8; o[k] = (uint8_t)(v < 0 ? 0 : v > 255 ? 255 : v); }
        if (punch) o[3] = 0;
    }
}

/* what the GPU's driver takes as it is: bit 0 PVRTC, bit 1 S3TC (asked once a context is current) */
static int host_tex_caps(void)
{
    static atomic_int caps = -1;
    int v = atomic_load(&caps);
    if (v >= 0) return v;
    const uint8_t *(*gs)(uint32_t) = (const uint8_t *(*)(uint32_t))tl_egl_resolve("glGetString");
    const char *e = gs ? (const char *)gs(0x1F03) : NULL;
    if (!e) return 0;
    v = (strstr(e, "texture_compression_pvrtc") ? 1 : 0) | (strstr(e, "texture_compression_s3tc") || strstr(e, "texture_compression_dxt5") ? 2 : 0);
    atomic_store(&caps, v);
    tl_log_line("a32: the GPU driver takes PVRTC textures: %s; S3TC: %s", (v & 1) ? "yes" : "no", (v & 2) ? "yes" : "no");
    return v;
}
static glent g_cti = { "glCompressedTexImage2D", "viiiiiiip", NULL, false };
static glent g_ctsi = { "glCompressedTexSubImage2D", "viiiiiiiip", NULL, false };
typedef void (*gl_ti_fn)(uint32_t, int32_t, int32_t, int32_t, int32_t, int32_t, uint32_t, uint32_t, const void *);
typedef void (*gl_cti_fn)(uint32_t, int32_t, uint32_t, int32_t, int32_t, int32_t, int32_t, const void *);
typedef void (*gl_ctsi_fn)(uint32_t, int32_t, int32_t, int32_t, int32_t, int32_t, uint32_t, int32_t, const void *);
/* glCompressedTexImage2D(target, level, format, w, h, border, size, data) and
 * glCompressedTexSubImage2D(target, level, x, y, w, h, format, size, data) */
static void gl_compressed_tex(a32dyn_cpu *c, void *data)
{
    bool sub = data == (void *)&g_ctsi;
    uint32_t fmt = sub ? ARG(c, 6) : c->r[2];
    bool atc = fmt == 0x8C92 || fmt == 0x8C93 || fmt == 0x87EE, pvr = fmt >= 0x8C00 && fmt <= 0x8C03;
    if (!atc && !pvr) { gl_call(c, data); return; }
    int32_t w = (int32_t)(sub ? ARG(c, 4) : c->r[3]), h = (int32_t)(sub ? ARG(c, 5) : ARG(c, 4));
    uint32_t size = sub ? ARG(c, 7) : ARG(c, 6), dva = sub ? ARG(c, 8) : ARG(c, 7);
    const uint8_t *src = dva ? H(dva) : NULL;
    int caps = host_tex_caps();
    if (pvr && (caps & 1) && w == h) { gl_call(c, data); return; }           /* the GPU's own PVRTC (Metal: square ones only) */
    bool bpp2 = fmt == 0x8C01 || fmt == 0x8C03;
    size_t blocks = (size_t)((w + 3) / 4) * (size_t)((h + 3) / 4), bs = fmt == 0x8C92 ? 8 : 16;
    size_t need = atc ? blocks * bs
                      : (size_t)(w < (bpp2 ? 16 : 8) ? (bpp2 ? 16 : 8) : w) * (size_t)(h < 8 ? 8 : h) * (bpp2 ? 2 : 4) / 8;
    if (w <= 0 || h <= 0 || w > 8192 || h > 8192 || (src && size < need) || (dva && !src)) { gl_call(c, data); return; }   /* the driver's error */
    static atomic_int said;
    if (atomic_fetch_add(&said, 1) < 4)
        tl_log_line("a32: %s texture %dx%d level %d (%u bytes): %s", atc ? "ATC" : "PVRTC", w, h, (int32_t)c->r[1], size,
                    atc && (caps & 2) ? "re-encoded as S3TC" : "decoded to RGBA8");
    gl_ti_fn ti = (gl_ti_fn)tl_egl_resolve("glTexImage2D"), tsi = (gl_ti_fn)tl_egl_resolve("glTexSubImage2D");
    if (atc && (caps & 2)) {
        gl_cti_fn cti = (gl_cti_fn)tl_egl_resolve("glCompressedTexImage2D");
        gl_ctsi_fn ctsi = (gl_ctsi_fn)tl_egl_resolve("glCompressedTexSubImage2D");
        uint32_t dfmt = fmt == 0x8C92 ? 0x83F0 : fmt == 0x8C93 ? 0x83F2 : 0x83F3;
        uint8_t *buf = src ? malloc(blocks * bs) : NULL;
        if (buf) atc_to_dxt(fmt, src, buf, blocks);
        if (sub) { if (ctsi && buf) ctsi(c->r[0], (int32_t)c->r[1], (int32_t)c->r[2], (int32_t)c->r[3], w, h, dfmt, (int32_t)(blocks * bs), buf); }
        else if (cti) cti(c->r[0], (int32_t)c->r[1], dfmt, w, h, 0, (int32_t)(blocks * bs), buf);
        free(buf);
        a32x_note(A32X_TEXUPLOAD, blocks * bs);
        void tl_egl_after_upload(void);
        tl_egl_after_upload();
        return;
    }
    uint8_t *px = src ? malloc((size_t)w * (size_t)h * 4) : NULL;
    if (px) { if (atc) atc_to_rgba(fmt, src, px, w, h); else pvr_to_rgba(src, px, (uint32_t)w, (uint32_t)h, bpp2); }
    if (sub) { if (tsi && px) tsi(c->r[0], (int32_t)c->r[1], (int32_t)c->r[2], (int32_t)c->r[3], w, h, 0x1908, 0x1401, px); }
    else if (ti) ti(c->r[0], (int32_t)c->r[1], 0x1908, w, h, 0, 0x1908, 0x1401, px);
    free(px);
    a32x_note(A32X_TEXUPLOAD, (uint64_t)w * (uint64_t)h * 4);
    void tl_egl_after_upload(void);     /* a loading thread's decoded uploads are flushed too, as gl_call's are */
    tl_egl_after_upload();
}

/* ------------------------------------------------------------------ the table */

typedef struct { const char *name; a32x_fn fn; } xent;
static const xent g_x[] = {
    { "malloc", x_malloc }, { "free", x_free }, { "calloc", x_calloc }, { "realloc", x_realloc },
    { "memalign", x_memalign }, { "posix_memalign", x_posix_memalign }, { "malloc_usable_size", x_malloc_usable_size },
    { "_Znwj", x_new }, { "_Znaj", x_new }, { "_ZnwjRKSt9nothrow_t", x_new }, { "_ZnajRKSt9nothrow_t", x_new },
    { "_ZdlPv", x_free }, { "_ZdaPv", x_free }, { "_ZdlPvRKSt9nothrow_t", x_free }, { "_ZdaPvRKSt9nothrow_t", x_free },
    { "strcat", x_strcat }, { "strncat", x_strncat }, { "strchr", x_strchr }, { "strrchr", x_strrchr },
    { "strstr", x_strstr }, { "strcasestr", x_strcasestr }, { "strpbrk", x_strpbrk }, { "strspn", x_strspn },
    { "strcspn", x_strcspn }, { "strcasecmp", x_strcasecmp }, { "strncasecmp", x_strncasecmp }, { "strcoll", x_strcoll },
    { "strdup", x_strdup }, { "strndup", x_strndup }, { "strnlen", x_strnlen }, { "strlcpy", x_strlcpy },
    { "strlcat", x_strlcat }, { "strtok", x_strtok }, { "strtok_r", x_strtok_r }, { "memchr", x_memchr },
    { "memrchr", x_memrchr }, { "strerror", x_strerror }, { "strerror_r", x_strerror_r }, { "basename", x_basename }, { "ctime", x_ctime }, { "atoi", x_atoi }, { "atol", x_atol }, { "atoll", x_atoll },
    { "atof", x_atof }, { "strtol", x_strtol }, { "strtoul", x_strtoul }, { "strtoll", x_strtoll },
    { "strtoull", x_strtoull }, { "strtod", x_strtod }, { "strtof", x_strtof }, { "abs", x_abs }, { "labs", x_abs },
    { "toupper", x_toupper }, { "tolower", x_tolower }, { "isalpha", x_isalpha }, { "isdigit", x_isdigit },
    { "isspace", x_isspace }, { "isupper", x_isupper }, { "islower", x_islower }, { "isalnum", x_isalnum },
    { "isxdigit", x_isxdigit }, { "ispunct", x_ispunct }, { "isprint", x_isprint }, { "iscntrl", x_iscntrl },
    { "isgraph", x_isgraph },
    { "sprintf", x_sprintf }, { "snprintf", x_snprintf }, { "vsprintf", x_vsprintf }, { "vsnprintf", x_vsnprintf },
    { "asprintf", x_asprintf }, { "printf", x_printf }, { "vprintf", x_vprintf }, { "puts", x_puts },
    { "putchar", x_putchar }, { "sscanf", x_sscanf }, { "vsscanf", x_vsscanf },
    { "__android_log_print", x_android_log_print }, { "__android_log_vprint", x_android_log_vprint },
    { "__android_log_write", x_android_log_write }, { "__android_log_assert", x_android_log_assert },
    { "fopen", x_fopen }, { "fdopen", x_fdopen }, { "tmpfile", x_tmpfile }, { "fclose", x_fclose }, { "fread", x_fread },
    { "fwrite", x_fwrite }, { "fputs", x_fputs }, { "fputc", x_fputc }, { "putc", x_fputc }, { "fgetc", x_fgetc },
    { "getc", x_fgetc }, { "ungetc", x_ungetc }, { "fgets", x_fgets }, { "fseek", x_fseek }, { "fseeko", x_fseek },
    { "ftell", x_ftell }, { "ftello", x_ftell }, { "rewind", x_rewind }, { "fflush", x_fflush }, { "feof", x_feof },
    { "ferror", x_ferror }, { "clearerr", x_clearerr }, { "fileno", x_fileno }, { "setvbuf", x_setvbuf },
    { "fprintf", x_fprintf }, { "vfprintf", x_vfprintf }, { "fscanf", x_fscanf },
    { "open", x_open }, { "lseek", x_lseek }, { "lseek64", x_lseek64 }, { "pread", x_pread }, { "fsync", x_fsync },
    { "dup", x_dup }, { "unlink", x_unlink }, { "rmdir", x_rmdir }, { "remove", x_remove }, { "mkdir", x_mkdir },
    { "access", x_access }, { "chdir", x_chdir }, { "rename", x_rename }, { "getcwd", x_getcwd }, { "stat", x_stat },
    { "lstat", x_lstat }, { "fstat", x_fstat }, { "opendir", x_opendir }, { "readdir", x_readdir },
    { "closedir", x_closedir }, { "mmap", x_mmap }, { "munmap", x_munmap },
    { "sinf", x_sinf }, { "cosf", x_cosf }, { "tanf", x_tanf }, { "asinf", x_asinf }, { "acosf", x_acosf },
    { "atanf", x_atanf }, { "sqrtf", x_sqrtf }, { "expf", x_expf }, { "logf", x_logf }, { "log10f", x_log10f },
    { "floorf", x_floorf }, { "ceilf", x_ceilf }, { "fabsf", x_fabsf }, { "roundf", x_roundf }, { "sinhf", x_sinhf },
    { "coshf", x_coshf }, { "tanhf", x_tanhf }, { "exp2f", x_exp2f }, { "log2f", x_log2f }, { "truncf", x_truncf },
    { "atan2f", x_atan2f }, { "powf", x_powf }, { "fmodf", x_fmodf }, { "hypotf", x_hypotf }, { "fminf", x_fminf },
    { "fmaxf", x_fmaxf }, { "sin", x_sin }, { "cos", x_cos }, { "tan", x_tan }, { "asin", x_asin }, { "acos", x_acos },
    { "atan", x_atan }, { "sqrt", x_sqrt }, { "exp", x_exp }, { "log", x_log }, { "log10", x_log10 },
    { "floor", x_floor }, { "ceil", x_ceil }, { "fabs", x_fabs }, { "round", x_round }, { "sinh", x_sinh },
    { "cosh", x_cosh }, { "tanh", x_tanh }, { "exp2", x_exp2 }, { "log2", x_log2 }, { "trunc", x_trunc },
    { "atan2", x_atan2 }, { "pow", x_pow }, { "fmod", x_fmod }, { "hypot", x_hypot }, { "fmin", x_fmin },
    { "fmax", x_fmax }, { "lroundf", x_lroundf }, { "lrintf", x_lrintf }, { "ldexpf", x_ldexpf }, { "ldexp", x_ldexp },
    { "frexpf", x_frexpf }, { "frexp", x_frexp }, { "modff", x_modff }, { "modf", x_modf }, { "rand", x_rand },
    { "srand", x_srand }, { "lrand48", x_lrand48 }, { "srand48", x_srand48 }, { "drand48", x_drand48 },
    { "time", x_time }, { "gettimeofday", x_gettimeofday }, { "clock_gettime", x_clock_gettime }, { "clock", x_clock },
    { "localtime", x_localtime }, { "gmtime", x_gmtime }, { "localtime_r", x_localtime_r }, { "gmtime_r", x_gmtime_r },
    { "mktime", x_mktime }, { "difftime", x_difftime }, { "strftime", x_strftime }, { "usleep", x_usleep },
    { "sleep", x_sleep }, { "nanosleep", x_nanosleep },
    { "pthread_mutexattr_init", x_mutexattr_init }, { "pthread_mutexattr_settype", x_mutexattr_settype },
    { "pthread_mutexattr_gettype", x_mutexattr_gettype }, { "pthread_mutexattr_destroy", x_ok },
    { "pthread_mutex_init", x_mutex_init }, { "pthread_mutex_lock", x_mutex_lock }, { "pthread_mutex_unlock", x_mutex_unlock },
    { "pthread_mutex_trylock", x_mutex_trylock }, { "pthread_mutex_destroy", x_ok }, { "pthread_cond_init", x_cond_init },
    { "pthread_cond_signal", x_cond_signal }, { "pthread_cond_broadcast", x_cond_broadcast }, { "pthread_cond_wait", x_cond_wait },
    { "pthread_cond_timedwait", x_cond_timedwait }, { "pthread_cond_timedwait_relative_np", x_cond_timedwait_rel }, { "pthread_cond_destroy", x_ok }, { "sem_init", x_sem_init },
    { "sem_post", x_sem_post }, { "sem_wait", x_sem_wait }, { "sem_trywait", x_sem_trywait }, { "sem_getvalue", x_sem_getvalue },
    { "sem_destroy", x_sem_destroy }, { "pthread_key_create", x_key_create }, { "pthread_key_delete", x_ok },
    { "pthread_getspecific", x_getspecific }, { "pthread_setspecific", x_setspecific }, { "pthread_create", x_pthread_create },
    { "pthread_join", x_pthread_join }, { "pthread_detach", x_pthread_detach }, { "pthread_self", x_pthread_self },
    { "pthread_equal", x_pthread_equal }, { "gettid", x_gettid }, { "getpid", x_getpid }, { "sched_yield", x_sched_yield },
    { "setjmp", x_setjmp }, { "_setjmp", x_setjmp }, { "sigsetjmp", x_setjmp }, { "longjmp", x_longjmp },
    { "_longjmp", x_longjmp }, { "siglongjmp", x_longjmp },
    { "abort", x_abort }, { "exit", x_exit }, { "_exit", x_exit }, { "raise", x_raise }, { "__assert2", x_assert2 },
    { "getenv", x_getenv }, { "__system_property_get", x_system_property_get }, { "sysconf", x_sysconf },
    { "getuid", x_getuid }, { "geteuid", x_getuid }, { "dlopen", x_dlopen }, { "dlsym", x_dlsym }, { "dlclose", x_ok },
    { "dlerror", x_dlerror }, { "signal", x_ok }, { "sigaction", x_ok }, { "atexit", x_ok },
    { "__cxa_guard_acquire", x_cxa_guard_acquire }, { "__cxa_guard_release", x_cxa_guard_release },
    { "__cxa_guard_abort", x_ok }, { "__cxa_pure_virtual", x_cxa_pure_virtual }, { "qsort", x_qsort },
    { "bsearch", x_bsearch }, { "__errno", x___errno },
    { "socket", x_socket }, { "connect", x_connect }, { "bind", x_bind }, { "listen", x_listen }, { "accept", x_accept },
    { "send", x_send }, { "recv", x_recv }, { "sendto", x_sendto }, { "recvfrom", x_recvfrom }, { "shutdown", x_shutdown },
    { "inet_addr", x_inet_addr }, { "inet_ntoa", x_inet_ntoa }, { "htonl", x_htonl }, { "htons", x_htons },
    { "ntohl", x_htonl }, { "ntohs", x_htons }, { "setsockopt", x_setsockopt }, { "getsockopt", x_getsockopt },
    { "getsockname", x_getsockname }, { "getpeername", x_getpeername }, { "select", x_select }, { "poll", x_poll },
    { "fcntl", x_fcntl }, { "ioctl", x_ioctl }, { "gethostbyname", x_gethostbyname }, { "gethostbyname_r", x_gethostbyname_r },
    { "inflateInit_", x_inflateInit_ }, { "inflateInit2_", x_inflateInit2_ }, { "deflateInit_", x_deflateInit_ },
    { "deflateInit2_", x_deflateInit2_ }, { "inflate", x_inflate }, { "deflate", x_deflate },
    { "inflateReset", x_inflateReset }, { "deflateReset", x_deflateReset }, { "inflateEnd", x_inflateEnd },
    { "deflateEnd", x_deflateEnd }, { "deflateBound", x_deflateBound }, { "uncompress", x_uncompress },
    { "compress", x_compress }, { "compress2", x_compress2 }, { "compressBound", x_compressBound }, { "crc32", x_crc32 },
    { "adler32", x_adler32 }, { "get_crc_table", x_get_crc_table }, { "zlibVersion", x_zlibVersion },
    { "gzopen", x_gzopen }, { "gzread", x_gzread }, { "gzwrite", x_gzwrite }, { "gzclose", x_gzclose },
    { "gzeof", x_gzeof }, { "gzseek", x_gzseek }, { "gztell", x_gztell }, { "gzgets", x_gzgets },
    { "slCreateEngine", x_slCreateEngine },
    { "getauxval", x_getauxval }, { "bsd_signal", x_bsd_signal }, { "sigprocmask", x_sigprocmask }, { "rintf", x_rintf },
    { "acosh", x_acosh }, { "asinh", x_asinh }, { "atanh", x_atanh }, { "cbrt", x_cbrt }, { "erf", x_erf }, { "erfc", x_erfc },
    { "expm1", x_expm1 }, { "lgamma", x_lgamma }, { "log1p", x_log1p }, { "logb", x_logb }, { "nearbyint", x_nearbyint },
    { "tgamma", x_tgamma }, { "nextafter", x_nextafter }, { "nextafterf", x_nextafterf }, { "remainder", x_remainder },
    { "remquo", x_remquo }, { "scalbn", x_scalbn }, { "scalbnl", x_scalbn }, { "llrint", x_llrint }, { "lrint", x_lrint },
    { "isnanf", x_isnanf }, { "__signbit", x___signbit }, { "__fpclassifyd", x___fpclassifyd }, { "__modsi3", x___modsi3 },
    { "__umodsi3", x___umodsi3 }, { "__moddi3", x___moddi3 }, { "__umoddi3", x___umoddi3 }, { "bcopy", x_bcopy },
    { "isblank", x_isblank }, { "fputwc", x_fputwc }, { "vasprintf", x_vasprintf }, { "inet_pton", x_inet_pton },
    { "gai_strerror", x_gai_strerror }, { "dl_unwind_find_exidx", x_dl_unwind_find_exidx },
    /* the older GNU name: STLport/gabi++ (Football Heroes PRO) asks for it weakly; without it the unwinder sees no table for
     * the game library and every C++ throw ends in std::terminate */
    { "__gnu_Unwind_Find_exidx", x_dl_unwind_find_exidx },
    { "AMotionEvent_getHistorySize", x_AMotionEvent_getHistorySize }, { "AMotionEvent_getHistoricalAxisValue", x_AMotionEvent_getHistoricalAxisValue },
    { "rint", x_rint }, { "__isfinite", x_isfinite }, { "memmem", x_memmem }, { "gethostname", x_gethostname },
    { "chmod", x_chmod }, { "fchmod", x_fchmod }, { "fchown", x_ok }, { "ftruncate", x_ftruncate }, { "utimes", x_utimes },
    { "mremap", x_mremap }, { "mlock", x_ok }, { "munlock", x_ok }, { "fgetpos", x_fgetpos }, { "fsetpos", x_fsetpos },
    { "setlocale", x_setlocale }, { "perror", x_perror }, { "openlog", x_ok }, { "closelog", x_ok }, { "syslog", x_syslog },
    { "getservbyname", x_null }, { "getpwuid", x_getpwuid }, { "inet_ntop", x_inet_ntop }, { "recvmsg", x_recvmsg },
    { "if_nametoindex", x_null }, { "sched_get_priority_max", x_null }, { "sched_get_priority_min", x_null },
    { "getgid", x_getuid }, { "getegid", x_getuid }, { "sem_timedwait", x_sem_timedwait },
    { "getaddrinfo", x_getaddrinfo }, { "freeaddrinfo", x_freeaddrinfo },
    { "wcslen", x_wcslen }, { "wcscmp", x_wcscmp }, { "wcsncpy", x_wcsncpy }, { "wmemcpy", x_wmemcpy },
    /* Unreal Engine 3 (Batman: Arkham City Lockdown, Arkham Origins) */
    { "vscanf", x_vscanf }, { "__assert", x_assert }, { "pause", x_pause }, { "umask", x_umask }, { "__swbuf", x_swbuf },
    { "sysinfo", x_sysinfo }, { "mkstemp", x_mkstemp }, { "wcsstr", x_wcsstr }, { "wcscat", x_wcscat }, { "wcschr", x_wcschr },
    { "wcsrchr", x_wcsrchr }, { "wcsncmp", x_wcsncmp }, { "swscanf", x_swscanf },
    { "wmemmove", x_wmemmove }, { "wmemset", x_wmemset }, { "iswalpha", x_iswalpha }, { "iswcntrl", x_iswcntrl },
    { "iswdigit", x_iswdigit }, { "iswprint", x_iswprint }, { "iswpunct", x_iswpunct }, { "iswspace", x_iswspace },
    { "iswxdigit", x_iswxdigit }, { "iswupper", x_iswupper }, { "iswlower", x_iswlower }, { "towlower", x_towlower },
    { "towupper", x_towupper }, { "glMapBufferOES", x_glMapBufferOES }, { "glUnmapBufferOES", x_glUnmapBufferOES },
    { "AInputQueue_attachLooper", x_AInputQueue_attachLooper }, { "AInputQueue_detachLooper", x_AInputQueue_detachLooper },
    { "AInputQueue_hasEvents", x_AInputQueue_hasEvents }, { "AInputQueue_getEvent", x_AInputQueue_getEvent },
    { "AInputQueue_preDispatchEvent", x_null }, { "AInputQueue_finishEvent", x_AInputQueue_finishEvent },
    { "AInputEvent_getType", x_AInputEvent_getType }, { "AInputEvent_getSource", x_AInputEvent_getSource },
    { "AInputEvent_getDeviceId", x_AInputEvent_getDeviceId }, { "AMotionEvent_getAction", x_AMotionEvent_getAction },
    { "AMotionEvent_getFlags", x_AMotionEvent_getFlags }, { "AMotionEvent_getMetaState", x_AMotionEvent_getMetaState },
    { "AMotionEvent_getButtonState", x_AMotionEvent_getButtonState }, { "AMotionEvent_getPointerCount", x_AMotionEvent_getPointerCount },
    { "AMotionEvent_getPointerId", x_AMotionEvent_getPointerId }, { "AMotionEvent_getX", x_AMotionEvent_getX },
    { "AMotionEvent_getY", x_AMotionEvent_getY }, { "AMotionEvent_getRawX", x_AMotionEvent_getRawX },
    { "AMotionEvent_getRawY", x_AMotionEvent_getRawY }, { "AMotionEvent_getPressure", x_AMotionEvent_getPressure },
    { "AMotionEvent_getSize", x_AMotionEvent_getSize }, { "AMotionEvent_getAxisValue", x_AMotionEvent_getAxisValue },
    { "AMotionEvent_getEventTime", x_AMotionEvent_getEventTime }, { "AKeyEvent_getAction", x_AKeyEvent_getAction },
    { "AKeyEvent_getKeyCode", x_AKeyEvent_getKeyCode }, { "AKeyEvent_getMetaState", x_AKeyEvent_getMetaState },
    { "AKeyEvent_getFlags", x_AKeyEvent_getFlags }, { "AKeyEvent_getRepeatCount", x_AKeyEvent_getRepeatCount },
    { "AConfiguration_new", x_AConfiguration_new }, { "AConfiguration_delete", x_AConfiguration_delete },
    { "AConfiguration_fromAssetManager", x_AConfiguration_fromAssetManager }, { "AConfiguration_getLanguage", x_AConfiguration_getLanguage },
    { "AConfiguration_getCountry", x_AConfiguration_getCountry }, { "AAssetManager_openDir", x_AAssetManager_openDir },
    { "AAssetDir_getNextFileName", x_AAssetDir_getNextFileName }, { "AAssetDir_close", x_AAssetDir_close },
    { "AAssetDir_rewind", x_AAssetDir_rewind }, { "pthread_exit", x_pthread_exit }, { "pthread_attr_getstacksize", x_attr_getstacksize },
    { "pthread_kill", x_ok }, { "pthread_setname_np", x_ok }, { "pthread_attr_destroy", x_ok },
    { "pthread_attr_setdetachstate", x_attr_setdetach }, { "pthread_attr_getdetachstate", x_attr_getdetach },
    { "pthread_attr_setstacksize", x_attr_setstacksize },
    { "AAsset_seek", x_AAsset_seek }, { "AAsset_seek64", x_AAsset_seek }, { "AAsset_getRemainingLength", x_AAsset_getRemainingLength },
    { "AAsset_openFileDescriptor", x_AAsset_openFileDescriptor }, { "ANativeWindow_setBuffersGeometry", x_null },
    { "ANativeWindow_getWidth", x_ANativeWindow_getWidth }, { "ANativeWindow_getHeight", x_ANativeWindow_getHeight },
    { "ANativeActivity_finish", x_ok }, { "ANativeActivity_setWindowFlags", x_ok }, { "ANativeActivity_showSoftInput", x_ok },
    { "ANativeActivity_hideSoftInput", x_ok },
    { "funopen", x_funopen }, { "syscall", x_syscall }, { "writev", x_writev }, { "readv", x_readv }, { "sendmsg", x_sendmsg },
    { "realpath", x_realpath }, { "epoll_create", x_epoll_create }, { "epoll_create1", x_epoll_create },
    { "epoll_ctl", x_epoll_ctl }, { "epoll_wait", x_epoll_wait }, { "epoll_pwait", x_epoll_wait },
    { "mbrtowc", x_mbrtowc }, { "wcrtomb", x_wcrtomb }, { "mbsrtowcs", x_mbsrtowcs }, { "mbstowcs", x_mbstowcs }, { "btowc", x_btowc }, { "wctob", x_wctob },
    { "wctype", x_wctype }, { "iswctype", x_iswctype }, { "wcscpy", x_wcscpy }, { "wmemchr", x_wmemchr }, { "wmemcmp", x_wmemcmp },
    { "wcscoll", x_wcscoll }, { "strxfrm", x_strxfrm }, { "wcsxfrm", x_wcsxfrm }, { "getwc", x_getwc }, { "fgetwc", x_getwc },
    { "putwc", x_fputwc }, { "ungetwc", x_ungetwc }, { "wcsftime", x_wcsftime }, { "swprintf", x_swprintf },
    { "vswprintf", x_vswprintf }, { "__isfinitef", x___isfinitef }, { "finitef", x___isfinitef }, { "__finitef", x___isfinitef },
    { "finite", x_isfinite }, { "__finite", x_isfinite }, { "__isinff", x___isinff }, { "isinff", x___isinff },
    { "__isinf", x___isinf }, { "isinf", x___isinf }, { "__isnan", x___isnan }, { "isnan", x___isnan }, { "__isnanf", x_isnanf },
    { "__isnormalf", x___isnormalf }, { "__isnormal", x___isnormal }, { "__cxa_finalize", x_ok },
    { "_ZN9__gnu_cxx18__exchange_and_addEPVii", x_gnu_exchange_and_add }, { "_ZN9__gnu_cxx12__atomic_addEPVii", x_gnu_atomic_add },
    { "__husk_sl_ok", sl_ok }, { "__husk_sl_out0", sl_out0 }, { "__husk_sl_out00", sl_out00 },
    { "__husk_sl_obj_state", sl_obj_state }, { "__husk_sl_rate_caps", sl_rate_caps }, { "__husk_sl_rate_range", sl_rate_range },
    { "__husk_sl_create", sl_create }, { "__husk_sl_player", sl_player }, { "__husk_sl_realize", sl_realize },
    { "__husk_sl_destroy", sl_destroy }, { "__husk_sl_get_itf", sl_get_itf }, { "__husk_sl_set_play", sl_set_play },
    { "__husk_sl_get_play", sl_get_play }, { "__husk_sl_duration", sl_duration }, { "__husk_sl_position", sl_position },
    { "__husk_sl_play_cb", sl_play_cb }, { "__husk_sl_play_mask", sl_play_mask }, { "__husk_sl_play_getmask", sl_play_getmask },
    { "__husk_sl_bq_enqueue", sl_bq_enqueue }, { "__husk_sl_bq_clear", sl_bq_clear }, { "__husk_sl_bq_state", sl_bq_state },
    { "__husk_sl_bq_cb", sl_bq_cb }, { "__husk_sl_vol_set", sl_vol_set }, { "__husk_sl_vol_get", sl_vol_get },
    { "__husk_sl_vol_max", sl_vol_max }, { "__husk_sl_vol_mute", sl_vol_mute }, { "__husk_sl_vol_getmute", sl_vol_getmute },
    { "__husk_sl_vol_pan_on", sl_vol_pan_on }, { "__husk_sl_vol_getpan_on", sl_vol_getpan_on }, { "__husk_sl_vol_pan", sl_vol_pan },
    { "__husk_sl_vol_getpan", sl_vol_getpan }, { "__husk_sl_set_rate", sl_set_rate }, { "__husk_sl_get_rate", sl_get_rate },
    { "__husk_sl_seek", sl_seek }, { "__husk_sl_set_loop", sl_set_loop }, { "__husk_sl_get_loop", sl_get_loop },
};

a32x_fn a32x_find(const char *name, void **data)
{
    if (data) *data = NULL;
    if (!name) return NULL;
    if (!strcmp(name, "glBindBuffer")) { if (data) *data = &g_bindbuf; return gl_bind_buffer; }
    if (!strcmp(name, "glMapBufferOES")) return x_glMapBufferOES;
    if (!strcmp(name, "glUnmapBufferOES")) return x_glUnmapBufferOES;
    if (!strcmp(name, "glShaderSource")) { if (data) *data = &g_shadersrc; return gl_shader_source; }
    if (!strcmp(name, "glGetString")) { if (data) *data = &g_getstring; return gl_get_string; }
    if (!strcmp(name, "glCompressedTexImage2D")) { if (data) *data = &g_cti; return gl_compressed_tex; }
    if (!strcmp(name, "glCompressedTexSubImage2D")) { if (data) *data = &g_ctsi; return gl_compressed_tex; }
    if (!strcmp(name, "wcslen")) atomic_store(&g_wide_user, true);      /* a wide-string game: see g_wide_user */
    if (!strncmp(name, "gl", 2)) {
        bool at_view = !strcmp(name, "glViewport") || !strcmp(name, "glScissor");
        for (size_t i = 0; i < sizeof(g_gl) / sizeof(g_gl[0]); i++)
            if (!strcmp(g_gl[i].name, name)) { if (data) *data = &g_gl[i]; return at_view ? gl_at_view : gl_call; }
        return NULL;
    }
    for (size_t i = 0; i < sizeof(g_x) / sizeof(g_x[0]); i++)
        if (!strcmp(g_x[i].name, name)) return g_x[i].fn;
    return NULL;
}
