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
static inline uint32_t VA(const void *host) { return host ? (uint32_t)((const uint8_t *)host - tl_a32_host(0)) : 0; }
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

/* Size classes of 16 << k bytes, each block led by an 8-byte header, freed blocks kept per class. The loader's
 * bump allocator (tl_a32_alloc) supplies the memory. */
#define NCLS 28
#define HEAP_MAGIC 0xA32A110Cu
static pthread_mutex_t g_heap_lk = PTHREAD_MUTEX_INITIALIZER;
static uint32_t g_free[NCLS];

static int size_class(uint32_t n)
{
    int k = 0;
    uint32_t s = 16;
    while (s < n && k < NCLS - 1) { s <<= 1; k++; }
    return k;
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
        uint32_t b = tl_a32_alloc((16u << k) + 16u);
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
    return k < NCLS ? 16u << k : 0;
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
static void x_mktime(a32dyn_cpu *c, void *d) { struct tm t; get_tm(c->r[0], &t); time_t r = mktime(&t); put_tm(c->r[0], &t); c->r[0] = (uint32_t)r; }
static void x_difftime(a32dyn_cpu *c, void *d) { RD(c, difftime((time_t)(int32_t)c->r[0], (time_t)(int32_t)c->r[1])); }
static void x_strftime(a32dyn_cpu *c, void *d)
{
    struct tm t; get_tm(c->r[3], &t);
    char *p = (char *)H(c->r[0]); const char *f = S(c->r[2]);
    c->r[0] = p && f ? (uint32_t)strftime(p, c->r[1], f, &t) : 0;
}
static void x_usleep(a32dyn_cpu *c, void *d) { usleep(c->r[0]); c->r[0] = 0; }
static void x_sleep(a32dyn_cpu *c, void *d) { c->r[0] = sleep(c->r[0]); }
static void x_nanosleep(a32dyn_cpu *c, void *d)
{
    struct timespec ts = { (time_t)(int32_t)ld32(c->r[0]), (long)(int32_t)ld32(c->r[0] + 4) };
    c->r[0] = ret_errno(nanosleep(&ts, NULL));
}

/* ------------------------------------------------------------------ threads: mutexes, conditions, semaphores, keys */

/* A guest mutex, condition or semaphore is one 32-bit word: zero (or a static initializer) until first used, then
 * 0x80000000 | the index of the host object made for it. */
#define HOBJ_MAX 65536
static void *g_hobj[HOBJ_MAX];
static atomic_uint g_nhobj = 1;
static pthread_mutex_t g_make_lk = PTHREAD_MUTEX_INITIALIZER;
typedef struct { pthread_mutex_t m; pthread_cond_t cv; uint32_t count; } hsem;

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
            st32(va, 0x80000000u | i);
        } else tl_log_line("a32: more than %d guest mutexes", HOBJ_MAX);
    }
    pthread_mutex_unlock(&g_make_lk);
    return o;
}
static void *new_mutex(uint32_t word)
{
    pthread_mutex_t *m = calloc(1, sizeof(*m));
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
static void x_mutex_lock(a32dyn_cpu *c, void *d) { pthread_mutex_t *m = make(c->r[0], new_mutex); c->r[0] = m ? (uint32_t)pthread_mutex_lock(m) : 0; }
static void x_mutex_unlock(a32dyn_cpu *c, void *d) { pthread_mutex_t *m = make(c->r[0], new_mutex); c->r[0] = m ? (uint32_t)pthread_mutex_unlock(m) : 0; }
static void x_mutex_trylock(a32dyn_cpu *c, void *d)
{
    pthread_mutex_t *m = make(c->r[0], new_mutex);
    int r = m ? pthread_mutex_trylock(m) : 0;
    c->r[0] = r == EBUSY ? 16 : (uint32_t)r;
}
static void x_cond_init(a32dyn_cpu *c, void *d) { st32(c->r[0], 0); make(c->r[0], new_cond); c->r[0] = 0; }
static void x_cond_signal(a32dyn_cpu *c, void *d) { pthread_cond_t *cv = make(c->r[0], new_cond); c->r[0] = cv ? (uint32_t)pthread_cond_signal(cv) : 0; }
static void x_cond_broadcast(a32dyn_cpu *c, void *d) { pthread_cond_t *cv = make(c->r[0], new_cond); c->r[0] = cv ? (uint32_t)pthread_cond_broadcast(cv) : 0; }
static void x_cond_wait(a32dyn_cpu *c, void *d)
{
    pthread_cond_t *cv = make(c->r[0], new_cond);
    pthread_mutex_t *m = make(c->r[1], new_mutex);
    c->r[0] = cv && m ? (uint32_t)pthread_cond_wait(cv, m) : 0;
}
static void x_cond_timedwait(a32dyn_cpu *c, void *d)
{
    pthread_cond_t *cv = make(c->r[0], new_cond);
    pthread_mutex_t *m = make(c->r[1], new_mutex);
    struct timespec ts = { (time_t)(int32_t)ld32(c->r[2]), (long)(int32_t)ld32(c->r[2] + 4) };
    int r = cv && m ? pthread_cond_timedwait(cv, m, &ts) : 0;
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
    if (s) { pthread_mutex_lock(&s->m); while (!s->count) pthread_cond_wait(&s->cv, &s->m); s->count--; pthread_mutex_unlock(&s->m); }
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
typedef struct { uint32_t pc, arg, ret; pthread_t th; bool used, detached, done; } gthread;
static gthread g_threads[1024];
static pthread_mutex_t g_threads_lk = PTHREAD_MUTEX_INITIALIZER;
static _Thread_local uint32_t t_self;
static void *gthread_main(void *p)
{
    gthread *t = p;
    t_self = (uint32_t)(t - g_threads);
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
    pthread_mutex_unlock(&g_threads_lk);
    if (i >= 1024) { c->r[0] = 11; return; }
    pthread_attr_t a;
    pthread_attr_init(&a);
    pthread_attr_setstacksize(&a, 1u << 20);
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
/* pthread_attr_setdetachstate / getdetachstate: kept in the attr's flags word, as bionic does, for pthread_create */
static void x_attr_setdetach(a32dyn_cpu *c, void *d) { uint32_t f = ld32(c->r[0]); st32(c->r[0], c->r[1] == 1 ? f | 1u : f & ~1u); c->r[0] = 0; }
static void x_attr_getdetach(a32dyn_cpu *c, void *d) { if (c->r[1]) st32(c->r[1], ld32(c->r[0]) & 1u); c->r[0] = 0; }
/* pthread_attr_getstacksize(attr, &size): the stack a guest thread gets here (x_pthread_create) */
static void x_attr_getstacksize(a32dyn_cpu *c, void *d) { if (c->r[1]) st32(c->r[1], 1u << 20); c->r[0] = 0; }
static void x_gettid(a32dyn_cpu *c, void *d) { uint64_t t = 0; pthread_threadid_np(NULL, &t); c->r[0] = (uint32_t)t; }
static void x_getpid(a32dyn_cpu *c, void *d) { c->r[0] = (uint32_t)getpid(); }
static void x_sched_yield(a32dyn_cpu *c, void *d) { sched_yield(); c->r[0] = 0; }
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
static void x_dlopen(a32dyn_cpu *c, void *d) { c->r[0] = 1; }
uint32_t tl_a32_known_import(const char *name);   /* husk-tl-arm32.c */
static void x_dlsym(a32dyn_cpu *c, void *d)
{
    const char *n = S(c->r[1]);
    uint32_t v = n ? tl_a32_lookup(n) : 0;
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

/* ------------------------------------------------------------------ OpenSL ES: silent */

/*
 * An engine that says yes to everything and plays nothing. Reporting OpenSL as unsupported is not enough: games
 * seldom check slCreateEngine's result and call through the object it should have returned. Every OpenSL object and
 * interface here is a guest block whose first word is its method table; the methods are import slots.
 * A buffer queue never calls back (nothing is played), so a game that refills from the callback just stops feeding it.
 */
static uint32_t data_block(uint32_t n);
static struct { uint32_t guid; const char *name; } g_sl_iid[48];
static int g_sl_niid;
static pthread_mutex_t g_sl_lk = PTHREAD_MUTEX_INITIALIZER;
static uint32_t g_sl_obj_vt, g_sl_engine_vt, g_sl_play_vt, g_sl_bq_vt, g_sl_vol_vt, g_sl_rate_vt, g_sl_generic_vt;

static void sl_ok(a32dyn_cpu *c, void *d) { c->r[0] = 0; }
static void sl_out0(a32dyn_cpu *c, void *d) { st32(c->r[1], 0); c->r[0] = 0; }                     /* Get*(self, *out) */
static void sl_out00(a32dyn_cpu *c, void *d) { st32(c->r[1], 0); st32(c->r[2], 0); c->r[0] = 0; }  /* Get*(self, *a, *b) */
static void sl_obj_state(a32dyn_cpu *c, void *d) { st32(c->r[1], 2); c->r[0] = 0; }               /* SL_OBJECT_STATE_REALIZED */
static void sl_duration(a32dyn_cpu *c, void *d) { st32(c->r[1], 0xFFFFFFFFu); c->r[0] = 0; }       /* SL_TIME_UNKNOWN */
static void sl_bq_state(a32dyn_cpu *c, void *d) { st32(c->r[1], 0); st32(c->r[1] + 4, 0); c->r[0] = 0; }
static void sl_set_play(a32dyn_cpu *c, void *d) { st32(c->r[0] + 4, c->r[1]); c->r[0] = 0; }      /* kept in the interface */
static void sl_get_play(a32dyn_cpu *c, void *d) { uint32_t s = ld32(c->r[0] + 4); st32(c->r[1], s ? s : 1); c->r[0] = 0; }

/* SLPlaybackRateItf: a real range (0.5x..2x), so games that clamp to it don't see a maximum of 0 */
static void sl_set_rate(a32dyn_cpu *c, void *d) { st32(c->r[0] + 4, c->r[1] & 0xffff); c->r[0] = 0; }
static void sl_get_rate(a32dyn_cpu *c, void *d) { uint32_t r = ld32(c->r[0] + 4); st16(c->r[1], (uint16_t)(r ? r : 1000)); c->r[0] = 0; }
static void sl_rate_caps(a32dyn_cpu *c, void *d) { st32(c->r[2], 0x2); c->r[0] = 0; }     /* GetCapabilitiesOfRate: NOPITCHCORAUDIO */
static void sl_rate_range(a32dyn_cpu *c, void *d)   /* GetRateRange(self, index, *min, *max, *step, *caps) */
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
        "__husk_sl_ok", "__husk_sl_ok", "__husk_sl_obj_state", "__husk_sl_get_itf", "__husk_sl_ok", "__husk_sl_ok",
        "__husk_sl_ok", "__husk_sl_ok", "__husk_sl_out00", "__husk_sl_ok" };
    static const char *const eng[] = {   /* Create LEDDevice VibraDevice AudioPlayer AudioRecorder MidiPlayer Listener
                                            3DGroup OutputMix MetadataExtractor ExtensionObject; Query*; IsExtensionSupported */
        "__husk_sl_create", "__husk_sl_create", "__husk_sl_create", "__husk_sl_create", "__husk_sl_create",
        "__husk_sl_create", "__husk_sl_create", "__husk_sl_create", "__husk_sl_create", "__husk_sl_create",
        "__husk_sl_out0", "__husk_sl_ok", "__husk_sl_out0", "__husk_sl_ok", "__husk_sl_out0" };
    static const char *const play[] = {  /* SetPlayState GetPlayState GetDuration GetPosition RegisterCallback
                                            SetCallbackEventsMask GetCallbackEventsMask SetMarkerPosition ClearMarkerPosition
                                            GetMarkerPosition SetPositionUpdatePeriod GetPositionUpdatePeriod */
        "__husk_sl_set_play", "__husk_sl_get_play", "__husk_sl_duration", "__husk_sl_out0", "__husk_sl_ok", "__husk_sl_ok",
        "__husk_sl_out0", "__husk_sl_ok", "__husk_sl_ok", "__husk_sl_out0", "__husk_sl_ok", "__husk_sl_out0" };
    static const char *const bq[] = {    /* Enqueue Clear GetState RegisterCallback */
        "__husk_sl_ok", "__husk_sl_ok", "__husk_sl_bq_state", "__husk_sl_ok" };
    static const char *const vol[] = {   /* SetVolumeLevel GetVolumeLevel GetMaxVolumeLevel SetMute GetMute
                                            EnableStereoPosition IsEnabledStereoPosition SetStereoPosition GetStereoPosition */
        "__husk_sl_ok", "__husk_sl_out0", "__husk_sl_out0", "__husk_sl_ok", "__husk_sl_out0", "__husk_sl_ok",
        "__husk_sl_out0", "__husk_sl_ok", "__husk_sl_out0" };
    static const char *const rate[] = {  /* SetRate GetRate SetPropertyConstraints GetProperties GetCapabilitiesOfRate GetRateRange */
        "__husk_sl_set_rate", "__husk_sl_get_rate", "__husk_sl_ok", "__husk_sl_out0", "__husk_sl_rate_caps", "__husk_sl_rate_range" };
    static const char *gen[32];
    for (int i = 0; i < 32; i++) gen[i] = "__husk_sl_ok";
    g_sl_engine_vt = sl_table(eng, 15);
    g_sl_play_vt = sl_table(play, 12);
    g_sl_bq_vt = sl_table(bq, 4);
    g_sl_vol_vt = sl_table(vol, 9);
    g_sl_rate_vt = sl_table(rate, 6);
    g_sl_generic_vt = sl_table(gen, 32);
    g_sl_obj_vt = sl_table(obj, 10);
}
static uint32_t sl_block(uint32_t vt)
{
    uint32_t b = data_block(16);
    if (b) { st32(b, vt); st32(b + 4, 0); }
    return b;
}
static void sl_create(a32dyn_cpu *c, void *d)
{
    pthread_mutex_lock(&g_sl_lk);
    sl_tables();
    st32(c->r[1], sl_block(g_sl_obj_vt));
    pthread_mutex_unlock(&g_sl_lk);
    c->r[0] = 0;
}
static void sl_get_itf(a32dyn_cpu *c, void *d)
{
    pthread_mutex_lock(&g_sl_lk);
    sl_tables();
    const char *nm = "";
    for (int i = 0; i < g_sl_niid; i++) if (g_sl_iid[i].guid == c->r[1]) { nm = g_sl_iid[i].name; break; }
    uint32_t vt = g_sl_generic_vt;
    if (!strcmp(nm, "SL_IID_ENGINE")) vt = g_sl_engine_vt;
    else if (!strcmp(nm, "SL_IID_PLAY")) vt = g_sl_play_vt;
    else if (strstr(nm, "BUFFERQUEUE")) vt = g_sl_bq_vt;
    else if (!strcmp(nm, "SL_IID_VOLUME")) vt = g_sl_vol_vt;
    else if (!strcmp(nm, "SL_IID_PLAYBACKRATE")) vt = g_sl_rate_vt;
    st32(c->r[2], sl_block(vt));
    pthread_mutex_unlock(&g_sl_lk);
    c->r[0] = 0;
}
static void x_slCreateEngine(a32dyn_cpu *c, void *d)
{
    static atomic_int said;
    if (!atomic_exchange(&said, 1)) tl_log_line("a32: OpenSL ES engine made (silent: no sound yet)");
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
                "%llu textures made, %llu deleted, %llu buffer uploads (%llu KiB)", (long long)(now - last),
                (unsigned long long)n[A32X_JSTRING], (unsigned long long)(b[A32X_JSTRING] >> 10),
                (unsigned long long)n[A32X_JARRAY], (unsigned long long)(b[A32X_JARRAY] >> 10),
                (unsigned long long)n[A32X_TEXUPLOAD], (unsigned long long)(b[A32X_TEXUPLOAD] >> 10),
                (unsigned long long)b[A32X_TEXGEN], (unsigned long long)b[A32X_TEXDEL],
                (unsigned long long)n[A32X_BUFDATA], (unsigned long long)(b[A32X_BUFDATA] >> 10));
}

/* ------------------------------------------------------------------ GLES 1 and 2 */

/* Each GL entry point by its signature: the return ('v' none, 'i' int, 'b' boolean, 's' string), then one letter per
 * argument: i int or enum, f float (in a core register), p a guest pointer, a a vertex-array pointer (an offset when a
 * buffer is bound to GL_ARRAY_BUFFER), e an index pointer (an offset when one is bound to GL_ELEMENT_ARRAY_BUFFER).
 * On the host every int-class argument goes in x0-x7 (then the stack) and every float in s0-s7, in order, so one
 * prototype calls them all. */
typedef struct { const char *name, *sig; void *fn; bool missing; } glent;
static _Thread_local uint32_t t_array_buf, t_elem_buf;

/* glMapBufferOES hands the game a guest block standing for the buffer (the driver's mapping is host memory the guest cannot
 * address) and glUnmapBufferOES uploads it. GL keeps a buffer's contents across a map, and games count on it: Score! maps its
 * vertex and index buffers again and again and appends after what it wrote last time. A fresh block each map turned everything
 * before the append point into garbage (the big stray triangles). So each mapped buffer keeps its block, a shadow of what the
 * buffer holds: the game's glBufferData and glBufferSubData on it update the shadow, and a buffer the shadow does not know yet
 * is read back from the driver once. */
typedef struct { uint32_t name, va, size; bool valid, mapped; } glshadow;
#define NSHADOW 1024
static glshadow g_shadow[NSHADOW];
static pthread_mutex_t g_shadow_lk = PTHREAD_MUTEX_INITIALIZER;
static uint32_t bound_buf(uint32_t target) { return target == 0x8892 ? t_array_buf : target == 0x8893 ? t_elem_buf : 0; }
static glshadow *shadow_of(uint32_t name, bool make)          /* under g_shadow_lk */
{
    glshadow *fr = NULL;
    for (int i = 0; i < NSHADOW; i++) {
        if (g_shadow[i].name == name) return &g_shadow[i];
        if (!g_shadow[i].name && !fr) fr = &g_shadow[i];
    }
    if (make && fr) { memset(fr, 0, sizeof(*fr)); fr->name = name; return fr; }
    return NULL;
}
void a32x_free(uint32_t p);
uint32_t a32x_malloc(uint32_t n);
static void shadow_drop(glshadow *s) { if (s->va) a32x_free(s->va); memset(s, 0, sizeof(*s)); }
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

static void gl_call(a32dyn_cpu *c, void *data)
{
    glent *e = data;
    if (!e->fn && !e->missing) {
        e->fn = tl_egl_resolve(e->name);
        if (!e->fn) { e->missing = true; tl_log_line("a32: %s is not in the GL driver", e->name); }
    }
    if (!e->fn) { c->r[0] = 0; return; }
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
    if (c->r[0] == 0x8892) t_array_buf = c->r[1];
    else if (c->r[0] == 0x8893) t_elem_buf = c->r[1];
    gl_call(c, data);
}
static glent g_shadersrc = { "glShaderSource", "v", NULL, false };
static void gl_shader_source(a32dyn_cpu *c, void *data)
{
    glent *e = data;
    if (!e->fn && !e->missing) { e->fn = tl_egl_resolve(e->name); e->missing = !e->fn; }
    if (!e->fn) return;
    uint32_t n = c->r[1] > 64 ? 64 : c->r[1];
    const char *src[64];
    for (uint32_t i = 0; i < n; i++) src[i] = S(ld32(c->r[2] + 4 * i));
    ((void (*)(uint32_t, int32_t, const char *const *, const int32_t *))e->fn)(c->r[0], (int32_t)n, src, (const int32_t *)(void *)H(c->r[3]));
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
    { "glGetShaderiv", "viip" }, { "glGetShaderInfoLog", "viipp" }, { "glGetUniformLocation", "iip" },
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
static void x_getaddrinfo(a32dyn_cpu *c, void *d)
{
    const char *node = S(c->r[0]), *serv = S(c->r[1]);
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
            if (!atomic_exchange(&full, 1)) tl_log_line("a32: glMapBufferOES: more than %d mapped buffers; mapping fails", NSHADOW);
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
static void x_ANativeWindow_getWidth(a32dyn_cpu *c, void *d) { c->r[0] = (uint32_t)tl_nwindow_width(HP(c->r[0])); }
static void x_ANativeWindow_getHeight(a32dyn_cpu *c, void *d) { c->r[0] = (uint32_t)tl_nwindow_height(HP(c->r[0])); }
#undef HOSTFN
#undef HP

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
    { "memrchr", x_memrchr }, { "strerror", x_strerror }, { "atoi", x_atoi }, { "atol", x_atol }, { "atoll", x_atoll },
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
    { "pthread_cond_timedwait", x_cond_timedwait }, { "pthread_cond_destroy", x_ok }, { "sem_init", x_sem_init },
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
    { "fcntl", x_fcntl }, { "ioctl", x_ioctl }, { "gethostbyname", x_gethostbyname },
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
    { "pthread_kill", x_ok }, { "pthread_setname_np", x_ok },
    { "pthread_attr_setdetachstate", x_attr_setdetach }, { "pthread_attr_getdetachstate", x_attr_getdetach },
    { "AAsset_seek", x_AAsset_seek }, { "AAsset_seek64", x_AAsset_seek }, { "AAsset_getRemainingLength", x_AAsset_getRemainingLength },
    { "AAsset_openFileDescriptor", x_AAsset_openFileDescriptor }, { "ANativeWindow_setBuffersGeometry", x_null },
    { "ANativeWindow_getWidth", x_ANativeWindow_getWidth }, { "ANativeWindow_getHeight", x_ANativeWindow_getHeight },
    { "ANativeActivity_finish", x_ok }, { "ANativeActivity_setWindowFlags", x_ok }, { "ANativeActivity_showSoftInput", x_ok },
    { "ANativeActivity_hideSoftInput", x_ok },
    { "__husk_sl_ok", sl_ok }, { "__husk_sl_out0", sl_out0 }, { "__husk_sl_out00", sl_out00 },
    { "__husk_sl_obj_state", sl_obj_state }, { "__husk_sl_set_rate", sl_set_rate }, { "__husk_sl_get_rate", sl_get_rate },
    { "__husk_sl_rate_caps", sl_rate_caps }, { "__husk_sl_rate_range", sl_rate_range }, { "__husk_sl_duration", sl_duration }, { "__husk_sl_bq_state", sl_bq_state },
    { "__husk_sl_set_play", sl_set_play }, { "__husk_sl_get_play", sl_get_play }, { "__husk_sl_create", sl_create },
    { "__husk_sl_get_itf", sl_get_itf },
};

a32x_fn a32x_find(const char *name, void **data)
{
    if (data) *data = NULL;
    if (!name) return NULL;
    if (!strcmp(name, "glBindBuffer")) { if (data) *data = &g_bindbuf; return gl_bind_buffer; }
    if (!strcmp(name, "glMapBufferOES")) return x_glMapBufferOES;
    if (!strcmp(name, "glUnmapBufferOES")) return x_glUnmapBufferOES;
    if (!strcmp(name, "glShaderSource")) { if (data) *data = &g_shadersrc; return gl_shader_source; }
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
