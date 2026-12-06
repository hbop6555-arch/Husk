/* Soccer Superstars 2012 replacement server, in-process: a C port of ss2012_server.py (the PC server the game was revived
 * against). The game dials its server on port 16011; Husk hands it one end of a socketpair and a detached thread here speaks
 * the protocol on the other end, so the game needs no PC, hotspot or VPN.
 *
 * Frame: u16 LE total length (incl. the 4-byte header), u16 LE cmd, body.
 * Reply: cmd+1, body = int8 result (0 = ok) + payload. Unknown commands get 4000 zero bytes.
 *
 * State (same files and JSON shape as the PC server, so a PC save can be copied in with the Files app):
 *   /sdcard/gamevil/ss2012_server/league.json   8-club league: you + 7 fictional clubs, double round robin, 7-day seasons
 *   /sdcard/gamevil/ss2012_server/event.json    5-round knockout event
 *   /sdcard/gamevil/ss2012_server/my_team.bin   your uploaded team, the template for computer opponents
 */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#include "husk-tl-ss2012-server.h"

#include <errno.h>
#include <fcntl.h>
#include <math.h>
#include <pthread.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <time.h>
#include <unistd.h>

void tl_log_line(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
const char *tl_path_resolve(const char *path, char *buf, size_t n);

#define SS_STATE_DIR "/sdcard/gamevil/ss2012_server"
#define SS_PAD 4000          /* zero payload size for unknown replies */
#define SS_STARS 999999      /* premium currency ("Stars"), sent on every login */
#define SS_SEASON_DAYS 7
#define SS_BLOB_MAX 2000
#define SS_NAME 128
#define SS_MAX_SCHED 64
#define SS_MAX_RES 64
#define SS_MAX_TEAM 32
#define SS_EVENT_NAME "Superstars Cup"

#define NELEM(a) (sizeof(a) / sizeof((a)[0]))

static const char *const RIVALS[] = { "Northbridge FC", "Real Costa", "AC Venturi", "Dynamo Kirov",
                                      "Sporting Lusa", "Olympique Verde", "Atletico Sol" };
static const char *const CUP_RIVALS[] = { "Village Rovers", "Harbor Town", "Ironbridge United", "Castello SC", "Royal Albion" };
static const char *const EVENT_ROUNDS[] = { "Round 1", "Round 2", "Quarter-final", "Semi-final", "Final" };
static const char *const EVENT_RIVALS[] = { "Lakeside Wanderers", "FC Granit", "Union Bellmare", "Inter Aurora", "Galaxy Stars" };
/* Opponent strength = multiplier on your own players' stats (shot/pass/physical/speed). */
static const struct { const char *name; double s; } STRENGTH[] = {
    { "Northbridge FC", 0.80 }, { "Real Costa", 0.88 }, { "AC Venturi", 0.95 }, { "Dynamo Kirov", 1.00 },
    { "Sporting Lusa", 1.05 }, { "Olympique Verde", 1.12 }, { "Atletico Sol", 1.20 },
    { "Village Rovers", 0.75 }, { "Harbor Town", 0.88 }, { "Ironbridge United", 1.00 },
    { "Castello SC", 1.10 }, { "Royal Albion", 1.22 },
    { "Lakeside Wanderers", 0.90 }, { "FC Granit", 1.00 }, { "Union Bellmare", 1.10 },
    { "Inter Aurora", 1.20 }, { "Galaxy Stars", 1.30 },
};
static const char *const SYL[] = { "ka", "ro", "mi", "ten", "vas", "lo", "dri", "gan", "sel", "tor", "bel", "nu", "ra", "fen",
                                   "do", "kis", "mar", "zo", "li", "van", "pe", "sto", "ga", "rin", "ul", "bo", "ne", "cas" };

static double strength_of(const char *name)
{
    for (size_t i = 0; i < NELEM(STRENGTH); i++)
        if (!strcmp(STRENGTH[i].name, name)) return STRENGTH[i].s;
    return 1.0;
}

/* One lock for everything below: the state files, the cup counter and the random generator. */
static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;
static char g_dir[1024];       /* the resolved state folder */
static unsigned g_cup_n;       /* each session's cup request series starts at opponent 0 (reset at login) */

/* ------------------------------------------------------------------------------------------------------------ random */

typedef struct { uint64_t s; } rng_t;

static uint64_t rng_next(rng_t *r)
{
    uint64_t z = (r->s += 0x9e3779b97f4a7c15ull);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    return z ^ (z >> 31);
}
static double rng_unit(rng_t *r) { return (double)(rng_next(r) >> 11) * (1.0 / 9007199254740992.0); }
static double rng_uniform(rng_t *r, double a, double b) { return a + (b - a) * rng_unit(r); }
static int rng_randint(rng_t *r, int a, int b) { return a + (int)(rng_next(r) % (uint64_t)(b - a + 1)); }
static void rng_seed_str(rng_t *r, const char *s)
{
    uint64_t h = 0xcbf29ce484222325ull;
    for (; *s; s++) { h ^= (uint8_t)*s; h *= 0x100000001b3ull; }
    r->s = h;
}

static rng_t g_rng;
static bool g_rng_seeded;
static rng_t *global_rng(void)
{
    if (!g_rng_seeded) {
        struct timespec ts; clock_gettime(CLOCK_REALTIME, &ts);
        g_rng.s = (uint64_t)ts.tv_sec * 1000000007ull ^ (uint64_t)ts.tv_nsec ^ (uint64_t)(uintptr_t)&g_rng;
        g_rng_seeded = true;
    }
    return &g_rng;
}

/* ------------------------------------------------------------------------------------------------------------ buffers */

typedef struct { uint8_t *p; size_t n, cap; bool err; } buf_t;

static bool b_grow(buf_t *b, size_t add)
{
    if (b->err) return false;
    if (b->n + add <= b->cap) return true;
    size_t cap = b->cap ? b->cap : 256;
    while (cap < b->n + add) cap *= 2;
    uint8_t *p = realloc(b->p, cap);
    if (!p) { b->err = true; return false; }
    b->p = p; b->cap = cap;
    return true;
}
static void b_put(buf_t *b, const void *d, size_t n) { if (n && b_grow(b, n)) { memcpy(b->p + b->n, d, n); b->n += n; } }
static void b_zero(buf_t *b, size_t n) { if (n && b_grow(b, n)) { memset(b->p + b->n, 0, n); b->n += n; } }
static void b_u8(buf_t *b, unsigned v) { uint8_t c = (uint8_t)v; b_put(b, &c, 1); }
static void b_u16(buf_t *b, unsigned v) { uint8_t c[2] = { (uint8_t)v, (uint8_t)(v >> 8) }; b_put(b, c, 2); }
static void b_u32(buf_t *b, uint32_t v) { uint8_t c[4] = { (uint8_t)v, (uint8_t)(v >> 8), (uint8_t)(v >> 16), (uint8_t)(v >> 24) }; b_put(b, c, 4); }
/* a NUL-padded n-byte field holding at most n-1 bytes of s */
static void b_cstr(buf_t *b, const char *s, size_t n)
{
    size_t l = strlen(s);
    if (l > n - 1) l = n - 1;
    b_put(b, s, l);
    b_zero(b, n - l);
}
static void put_cstr(uint8_t *dst, const char *s, size_t n)
{
    size_t l = strlen(s);
    if (l > n - 1) l = n - 1;
    memcpy(dst, s, l);
    memset(dst + l, 0, n - l);
}
static void put_u32(uint8_t *d, uint32_t v) { d[0] = (uint8_t)v; d[1] = (uint8_t)(v >> 8); d[2] = (uint8_t)(v >> 16); d[3] = (uint8_t)(v >> 24); }
static unsigned get_u16(const uint8_t *d) { return (unsigned)d[0] | (unsigned)d[1] << 8; }
static uint32_t get_u32(const uint8_t *d) { return (uint32_t)d[0] | (uint32_t)d[1] << 8 | (uint32_t)d[2] << 16 | (uint32_t)d[3] << 24; }

/* ------------------------------------------------------------------------------------------------------------ files */

static void path_in_dir(char *out, size_t n, const char *name) { snprintf(out, n, "%s/%s", g_dir, name); }

static void mkdir_p(const char *dir)
{
    char tmp[1024];
    snprintf(tmp, sizeof(tmp), "%s", dir);
    for (char *p = tmp + 1; *p; p++)
        if (*p == '/') { *p = 0; mkdir(tmp, 0755); *p = '/'; }
    mkdir(tmp, 0755);
}

/* the whole file, NUL-terminated (malloc'd), or NULL */
static char *read_file(const char *path, size_t *len)
{
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    size_t cap = 4096, n = 0;
    char *d = malloc(cap + 1);
    while (d) {
        size_t got = fread(d + n, 1, cap - n, f);
        n += got;
        if (n < cap) break;
        if (cap >= (64u << 20)) break;
        char *nd = realloc(d, cap * 2 + 1);
        if (!nd) { free(d); d = NULL; break; }
        d = nd; cap *= 2;
    }
    fclose(f);
    if (!d) return NULL;
    d[n] = 0;
    if (len) *len = n;
    return d;
}

static bool write_file_atomic(const char *path, const void *data, size_t len)
{
    char tmp[1100];
    snprintf(tmp, sizeof(tmp), "%s.tmp", path);
    FILE *f = fopen(tmp, "wb");
    if (!f) { tl_log_line("ss2012: cannot write %s (errno %d)", tmp, errno); return false; }
    bool ok = fwrite(data, 1, len, f) == len;
    ok = (fclose(f) == 0) && ok;
    if (!ok || rename(tmp, path) != 0) { tl_log_line("ss2012: cannot write %s (errno %d)", path, errno); unlink(tmp); return false; }
    return true;
}

/* ------------------------------------------------------------------------------------------------------------ JSON */

typedef enum { J_NULL, J_BOOL, J_NUM, J_STR, J_ARR, J_OBJ } jtype;
typedef struct jv jv;
struct jv {
    jtype t;
    double num;
    char *s;           /* J_STR */
    int n, cap;        /* J_ARR / J_OBJ */
    jv **items;
    char **keys;       /* J_OBJ */
};

static void jfree(jv *v)
{
    if (!v) return;
    free(v->s);
    for (int i = 0; i < v->n; i++) { jfree(v->items[i]); if (v->keys) free(v->keys[i]); }
    free(v->items); free(v->keys); free(v);
}

typedef struct { const char *p, *e; } jcur;

static void jws(jcur *c) { while (c->p < c->e && (*c->p == ' ' || *c->p == '\t' || *c->p == '\n' || *c->p == '\r')) c->p++; }

static void utf8_put(buf_t *b, uint32_t cp)
{
    if (cp < 0x80) b_u8(b, cp);
    else if (cp < 0x800) { b_u8(b, 0xc0 | (cp >> 6)); b_u8(b, 0x80 | (cp & 0x3f)); }
    else if (cp < 0x10000) { b_u8(b, 0xe0 | (cp >> 12)); b_u8(b, 0x80 | ((cp >> 6) & 0x3f)); b_u8(b, 0x80 | (cp & 0x3f)); }
    else { b_u8(b, 0xf0 | (cp >> 18)); b_u8(b, 0x80 | ((cp >> 12) & 0x3f)); b_u8(b, 0x80 | ((cp >> 6) & 0x3f)); b_u8(b, 0x80 | (cp & 0x3f)); }
}

static bool jhex4(jcur *c, uint32_t *out)
{
    if (c->e - c->p < 4) return false;
    uint32_t v = 0;
    for (int i = 0; i < 4; i++) {
        char h = c->p[i];
        v <<= 4;
        if (h >= '0' && h <= '9') v |= (uint32_t)(h - '0');
        else if (h >= 'a' && h <= 'f') v |= (uint32_t)(h - 'a' + 10);
        else if (h >= 'A' && h <= 'F') v |= (uint32_t)(h - 'A' + 10);
        else return false;
    }
    c->p += 4;
    *out = v;
    return true;
}

/* a string literal, the cursor on its opening quote; malloc'd UTF-8 or NULL */
static char *jstring(jcur *c)
{
    if (c->p >= c->e || *c->p != '"') return NULL;
    c->p++;
    buf_t b = { 0 };
    while (c->p < c->e && *c->p != '"') {
        char ch = *c->p++;
        if (ch != '\\') { b_u8(&b, (uint8_t)ch); continue; }
        if (c->p >= c->e) break;
        char esc = *c->p++;
        switch (esc) {
        case '"': b_u8(&b, '"'); break;
        case '\\': b_u8(&b, '\\'); break;
        case '/': b_u8(&b, '/'); break;
        case 'b': b_u8(&b, '\b'); break;
        case 'f': b_u8(&b, '\f'); break;
        case 'n': b_u8(&b, '\n'); break;
        case 'r': b_u8(&b, '\r'); break;
        case 't': b_u8(&b, '\t'); break;
        case 'u': {
            uint32_t cp;
            if (!jhex4(c, &cp)) { free(b.p); return NULL; }
            if (cp >= 0xd800 && cp < 0xdc00 && c->e - c->p >= 6 && c->p[0] == '\\' && c->p[1] == 'u') {
                jcur save = *c; uint32_t lo;
                c->p += 2;
                if (jhex4(c, &lo) && lo >= 0xdc00 && lo < 0xe000) cp = 0x10000 + ((cp - 0xd800) << 10) + (lo - 0xdc00);
                else *c = save;
            }
            utf8_put(&b, cp);
            break;
        }
        default: free(b.p); return NULL;
        }
    }
    if (c->p >= c->e || b.err) { free(b.p); return NULL; }
    c->p++;   /* closing quote */
    b_u8(&b, 0);
    if (b.err) { free(b.p); return NULL; }
    return (char *)b.p;
}

static jv *jnew(jtype t) { jv *v = calloc(1, sizeof(jv)); if (v) v->t = t; return v; }

static bool jappend(jv *v, char *key, jv *item)
{
    if (v->n == v->cap) {
        int cap = v->cap ? v->cap * 2 : 8;
        jv **items = realloc(v->items, (size_t)cap * sizeof(jv *));
        if (!items) return false;
        v->items = items;
        if (v->t == J_OBJ) {
            char **keys = realloc(v->keys, (size_t)cap * sizeof(char *));
            if (!keys) return false;
            v->keys = keys;
        }
        v->cap = cap;
    }
    v->items[v->n] = item;
    if (v->t == J_OBJ) v->keys[v->n] = key;
    v->n++;
    return true;
}

static jv *jvalue(jcur *c, int depth)
{
    if (depth > 32) return NULL;
    jws(c);
    if (c->p >= c->e) return NULL;
    char ch = *c->p;
    if (ch == '{' || ch == '[') {
        bool obj = ch == '{';
        jv *v = jnew(obj ? J_OBJ : J_ARR);
        if (!v) return NULL;
        c->p++;
        jws(c);
        if (c->p < c->e && *c->p == (obj ? '}' : ']')) { c->p++; return v; }
        for (;;) {
            char *key = NULL;
            if (obj) {
                jws(c);
                key = jstring(c);
                if (!key) { jfree(v); return NULL; }
                jws(c);
                if (c->p >= c->e || *c->p != ':') { free(key); jfree(v); return NULL; }
                c->p++;
            }
            jv *item = jvalue(c, depth + 1);
            if (!item || !jappend(v, key, item)) { free(key); jfree(item); jfree(v); return NULL; }
            jws(c);
            if (c->p < c->e && *c->p == ',') { c->p++; continue; }
            if (c->p < c->e && *c->p == (obj ? '}' : ']')) { c->p++; return v; }
            jfree(v);
            return NULL;
        }
    }
    if (ch == '"') {
        char *s = jstring(c);
        if (!s) return NULL;
        jv *v = jnew(J_STR);
        if (!v) { free(s); return NULL; }
        v->s = s;
        return v;
    }
    if (c->e - c->p >= 4 && !strncmp(c->p, "true", 4)) { c->p += 4; jv *v = jnew(J_BOOL); if (v) v->num = 1; return v; }
    if (c->e - c->p >= 5 && !strncmp(c->p, "false", 5)) { c->p += 5; return jnew(J_BOOL); }
    if (c->e - c->p >= 4 && !strncmp(c->p, "null", 4)) { c->p += 4; return jnew(J_NULL); }
    if (ch == '-' || (ch >= '0' && ch <= '9')) {
        char *end;
        double d = strtod(c->p, &end);   /* the file buffer is NUL-terminated */
        if (end == c->p || end > c->e) return NULL;
        c->p = end;
        jv *v = jnew(J_NUM);
        if (v) v->num = d;
        return v;
    }
    return NULL;
}

static jv *jparse(const char *text, size_t len)
{
    jcur c = { text, text + len };
    jv *v = jvalue(&c, 0);
    if (!v) return NULL;
    jws(&c);
    if (c.p != c.e) { jfree(v); return NULL; }
    return v;
}

static jv *jget(const jv *o, const char *key)
{
    if (!o || o->t != J_OBJ) return NULL;
    for (int i = 0; i < o->n; i++) if (!strcmp(o->keys[i], key)) return o->items[i];
    return NULL;
}
static bool jint(const jv *v, long long *out)
{
    if (!v || v->t != J_NUM) return false;
    *out = (long long)v->num;
    return true;
}
static long long jint_or0(const jv *v) { long long x = 0; jint(v, &x); return x; }

static void jw_str(buf_t *b, const char *s)
{
    b_u8(b, '"');
    for (const uint8_t *p = (const uint8_t *)s; *p; p++) {
        if (*p == '"' || *p == '\\') { b_u8(b, '\\'); b_u8(b, *p); }
        else if (*p == '\n') b_put(b, "\\n", 2);
        else if (*p == '\r') b_put(b, "\\r", 2);
        else if (*p == '\t') b_put(b, "\\t", 2);
        else if (*p < 0x20 || *p == 0x7f) { char u[8]; snprintf(u, sizeof(u), "\\u%04x", *p); b_put(b, u, 6); }
        else b_u8(b, *p);
    }
    b_u8(b, '"');
}
static void jw_raw(buf_t *b, const char *s) { b_put(b, s, strlen(s)); }
static void jw_ll(buf_t *b, long long v) { char t[32]; snprintf(t, sizeof(t), "%lld", v); jw_raw(b, t); }

/* Replace invalid UTF-8 with U+FFFD, as Python's decode('utf-8', 'replace') does, so the JSON files stay loadable on the PC. */
static void utf8_sanitize(const uint8_t *in, size_t n, char *out, size_t outn)
{
    buf_t b = { 0 };
    for (size_t i = 0; i < n;) {
        uint8_t c = in[i];
        size_t len = c < 0x80 ? 1 : (c & 0xe0) == 0xc0 ? 2 : (c & 0xf0) == 0xe0 ? 3 : (c & 0xf8) == 0xf0 ? 4 : 0;
        bool ok = len && i + len <= n && !(len == 2 && c < 0xc2);
        for (size_t k = 1; ok && k < len; k++) ok = (in[i + k] & 0xc0) == 0x80;
        if (ok) { b_put(&b, in + i, len); i += len; }
        else { utf8_put(&b, 0xfffd); i++; }
    }
    b_u8(&b, 0);
    snprintf(out, outn, "%s", b.p && !b.err ? (char *)b.p : "");
    free(b.p);
}

/* Python's str.isprintable(), roughly: no control characters */
static bool printable(const char *s)
{
    for (const uint8_t *p = (const uint8_t *)s; *p; p++) {
        if (*p < 0x20 || *p == 0x7f) return false;
        if (p[0] == 0xc2 && p[1] >= 0x80 && p[1] <= 0xa0) return false;   /* C1 controls and NBSP */
    }
    return true;
}

/* ------------------------------------------------------------------------------------------------------------ league */

typedef struct { char name[SS_NAME]; long long w, d, l, gf, ga; } team_t;
typedef struct { char opp[SS_NAME]; int state, my, their; } res_t;
typedef struct {
    long long season, start, end;
    char my_name[SS_NAME];
    int nsched; char sched[SS_MAX_SCHED][SS_NAME];
    int nres; res_t res[SS_MAX_RES];
    int nteam; team_t team[SS_MAX_TEAM];
} league_t;

static league_t g_st;

static team_t *find_team(league_t *st, const char *name, bool add)
{
    for (int i = 0; i < st->nteam; i++) if (!strcmp(st->team[i].name, name)) return &st->team[i];
    if (!add || st->nteam >= SS_MAX_TEAM) return NULL;
    team_t *t = &st->team[st->nteam++];
    memset(t, 0, sizeof(*t));
    snprintf(t->name, sizeof(t->name), "%s", name);
    return t;
}

static void new_season(league_t *st, const char *my_name, long long season)
{
    char keep[SS_NAME];
    snprintf(keep, sizeof(keep), "%s", my_name);
    long long now = (long long)time(NULL);
    rng_t r = { (uint64_t)now };
    const char *order[NELEM(RIVALS)];
    for (size_t i = 0; i < NELEM(RIVALS); i++) order[i] = RIVALS[i];
    for (size_t i = NELEM(order) - 1; i > 0; i--) {
        size_t j = (size_t)rng_randint(&r, 0, (int)i);
        const char *t = order[i]; order[i] = order[j]; order[j] = t;
    }
    memset(st, 0, sizeof(*st));
    st->season = season;
    st->start = now;
    st->end = now + SS_SEASON_DAYS * 86400LL;
    snprintf(st->my_name, sizeof(st->my_name), "%s", keep);
    st->nsched = 2 * (int)NELEM(order);
    for (size_t i = 0; i < NELEM(order); i++) {
        snprintf(st->sched[i], SS_NAME, "%s", order[i]);
        snprintf(st->sched[2 * NELEM(order) - 1 - i], SS_NAME, "%s", order[i]);
    }
    for (size_t i = 0; i < NELEM(RIVALS); i++) find_team(st, RIVALS[i], true);
    find_team(st, st->my_name, true);
}

static void save_state(const league_t *st)
{
    buf_t b = { 0 };
    jw_raw(&b, "{\n \"season\": "); jw_ll(&b, st->season);
    jw_raw(&b, ",\n \"start\": "); jw_ll(&b, st->start);
    jw_raw(&b, ",\n \"end\": "); jw_ll(&b, st->end);
    jw_raw(&b, ",\n \"my_name\": "); jw_str(&b, st->my_name);
    jw_raw(&b, ",\n \"schedule\": [");
    for (int i = 0; i < st->nsched; i++) { jw_raw(&b, i ? ",\n  " : "\n  "); jw_str(&b, st->sched[i]); }
    jw_raw(&b, st->nsched ? "\n ],\n \"results\": [" : "],\n \"results\": [");
    for (int i = 0; i < st->nres; i++) {
        const res_t *r = &st->res[i];
        jw_raw(&b, i ? ",\n  {\n   \"opp\": " : "\n  {\n   \"opp\": "); jw_str(&b, r->opp);
        jw_raw(&b, ",\n   \"state\": "); jw_ll(&b, r->state);
        jw_raw(&b, ",\n   \"my\": "); jw_ll(&b, r->my);
        jw_raw(&b, ",\n   \"their\": "); jw_ll(&b, r->their);
        jw_raw(&b, "\n  }");
    }
    jw_raw(&b, st->nres ? "\n ],\n \"table\": {" : "],\n \"table\": {");
    for (int i = 0; i < st->nteam; i++) {
        const team_t *t = &st->team[i];
        jw_raw(&b, i ? ",\n  " : "\n  "); jw_str(&b, t->name);
        jw_raw(&b, ": {\n   \"w\": "); jw_ll(&b, t->w);
        jw_raw(&b, ",\n   \"d\": "); jw_ll(&b, t->d);
        jw_raw(&b, ",\n   \"l\": "); jw_ll(&b, t->l);
        jw_raw(&b, ",\n   \"gf\": "); jw_ll(&b, t->gf);
        jw_raw(&b, ",\n   \"ga\": "); jw_ll(&b, t->ga);
        jw_raw(&b, "\n  }");
    }
    jw_raw(&b, st->nteam ? "\n }\n}" : "}\n}");
    if (!b.err) {
        char path[1100];
        path_in_dir(path, sizeof(path), "league.json");
        write_file_atomic(path, b.p, b.n);
    }
    free(b.p);
}

static bool league_from_json(league_t *st, const jv *o)
{
    jv *my = jget(o, "my_name"), *sched = jget(o, "schedule"), *res = jget(o, "results"), *table = jget(o, "table");
    memset(st, 0, sizeof(*st));
    if (!jint(jget(o, "season"), &st->season) || !jint(jget(o, "start"), &st->start) || !jint(jget(o, "end"), &st->end)) return false;
    if (!my || my->t != J_STR || !sched || sched->t != J_ARR || !res || res->t != J_ARR || !table || table->t != J_OBJ) return false;
    snprintf(st->my_name, sizeof(st->my_name), "%s", my->s);
    for (int i = 0; i < sched->n && st->nsched < SS_MAX_SCHED; i++) {
        if (sched->items[i]->t != J_STR) return false;
        snprintf(st->sched[st->nsched++], SS_NAME, "%s", sched->items[i]->s);
    }
    for (int i = 0; i < res->n && st->nres < SS_MAX_RES; i++) {
        jv *r = res->items[i], *opp = jget(r, "opp");
        if (!opp || opp->t != J_STR) return false;
        res_t *d = &st->res[st->nres++];
        snprintf(d->opp, sizeof(d->opp), "%s", opp->s);
        d->state = (int)jint_or0(jget(r, "state"));
        d->my = (int)jint_or0(jget(r, "my"));
        d->their = (int)jint_or0(jget(r, "their"));
    }
    for (int i = 0; i < table->n && st->nteam < SS_MAX_TEAM; i++) {
        team_t *t = &st->team[st->nteam++];
        jv *row = table->items[i];
        snprintf(t->name, sizeof(t->name), "%s", table->keys[i]);
        t->w = jint_or0(jget(row, "w")); t->d = jint_or0(jget(row, "d")); t->l = jint_or0(jget(row, "l"));
        t->gf = jint_or0(jget(row, "gf")); t->ga = jint_or0(jget(row, "ga"));
    }
    return true;
}

/* league.json into g_st (lock held): a missing or unreadable file starts season 1; a finished season rolls over. */
static league_t *load_state(void)
{
    char path[1100];
    path_in_dir(path, sizeof(path), "league.json");
    size_t len = 0;
    char *text = read_file(path, &len);
    jv *o = text ? jparse(text, len) : NULL;
    bool ok = o && o->t == J_OBJ && league_from_json(&g_st, o);
    jfree(o);
    if (!ok) {
        if (text) {   /* keep a copy of a file we could not read rather than overwrite it silently */
            char bad[1100];
            snprintf(bad, sizeof(bad), "%s.bad", path);
            rename(path, bad);
            tl_log_line("ss2012: league.json unreadable, kept as league.json.bad; starting a new league");
        }
        new_season(&g_st, "HEROES", 1);
        save_state(&g_st);
    }
    free(text);
    if ((long long)time(NULL) >= g_st.end || g_st.nres >= g_st.nsched) {
        new_season(&g_st, g_st.my_name, g_st.season + 1);
        save_state(&g_st);
    }
    return &g_st;
}

static void set_my_name(const char *name)
{
    league_t *st = load_state();
    if (!name[0] || !strcmp(name, st->my_name)) return;
    team_t row = { { 0 }, 0, 0, 0, 0, 0 };
    for (int i = 0; i < st->nteam; i++)
        if (!strcmp(st->team[i].name, st->my_name)) {
            row = st->team[i];
            memmove(&st->team[i], &st->team[i + 1], (size_t)(st->nteam - i - 1) * sizeof(team_t));
            st->nteam--;
            break;
        }
    team_t *t = find_team(st, name, true);
    if (t) { row.name[0] = 0; snprintf(row.name, sizeof(row.name), "%s", name); *t = row; }
    snprintf(st->my_name, sizeof(st->my_name), "%s", name);
    save_state(st);
    tl_log_line("ss2012:    club name -> %s", name);
}

static long long points(const team_t *t) { return t->w * 3 + t->d; }

static long long next_midnight(void)
{
    time_t now = time(NULL);
    struct tm tm;
    localtime_r(&now, &tm);
    tm.tm_mday += 1; tm.tm_hour = 0; tm.tm_min = 0; tm.tm_sec = 0; tm.tm_isdst = -1;
    return (long long)mktime(&tm);
}

/* ------------------------------------------------------------------------------------------------------------ opponents */

/* Offsets of player names: an uppercase-initial ASCII name preceded by 4 u16 stats (30..999). */
static int player_slots(const uint8_t *blob, size_t len, size_t *out, int max)
{
    int n = 0;
    for (size_t i = 56; i + 4 < len && n < max; i++) {
        if (!(blob[i] >= 'A' && blob[i] <= 'Z' && blob[i - 1] == 0 && blob[i + 1] >= 'a' && blob[i + 1] <= 'z' &&
              blob[i + 2] >= 'a' && blob[i + 2] <= 'z')) continue;
        bool ok = true;
        for (int k = 0; k < 4 && ok; k++) { unsigned s = get_u16(blob + i - 8 + 2 * k); ok = s >= 30 && s <= 999; }
        if (ok) out[n++] = i;
    }
    return n;
}

/* Your uploaded team, renamed and re-rated: every player gets a made-up name and stats scaled by the club's strength
 * (+/- 6% per player), so each rival plays and looks different. Returns the blob length (0 = no team uploaded yet). */
static size_t opponent_blob(const char *name, uint8_t blob[SS_BLOB_MAX])
{
    char path[1100];
    path_in_dir(path, sizeof(path), "my_team.bin");
    size_t len = 0;
    char *d = read_file(path, &len);
    if (!d) return 0;
    if (len > SS_BLOB_MAX) len = SS_BLOB_MAX;
    memcpy(blob, d, len);
    free(d);
    if (len < 48) { memset(blob + len, 0, 48 - len); len = 48; }
    put_cstr(blob, name, 48);
    rng_t r;
    rng_seed_str(&r, name);
    double base = strength_of(name);
    size_t slots[256];
    int n = player_slots(blob, len, slots, (int)NELEM(slots));
    for (int s = 0; s < n; s++) {
        size_t i = slots[s];
        double f = base * rng_uniform(&r, 0.94, 1.06);
        for (int k = 0; k < 4; k++) {
            uint8_t *p = blob + i - 8 + 2 * k;
            double v = rint(get_u16(p) * f);
            unsigned st = v < 30 ? 30 : v > 999 ? 999 : (unsigned)v;
            p[0] = (uint8_t)st; p[1] = (uint8_t)(st >> 8);
        }
        char pname[64] = { 0 };
        int syl = rng_randint(&r, 2, 3);
        for (int k = 0; k < syl; k++) strcat(pname, SYL[rng_randint(&r, 0, (int)NELEM(SYL) - 1)]);
        pname[0] = (char)(pname[0] - 'a' + 'A');
        size_t pl = strlen(pname);
        if (pl > 11) pl = 11;
        for (size_t k = 0; k < pl && i + k < len; k++) blob[i + k] = (uint8_t)pname[k];
        if (i + pl < len) blob[i + pl] = 0;
    }
    return len;
}

static void b_blob2000(buf_t *b, const uint8_t *blob, size_t len)
{
    b_u16(b, (unsigned)len);
    b_put(b, blob, len);
    b_zero(b, SS_BLOB_MAX - len);
}

/* ------------------------------------------------------------------------------------------------------------ event */

typedef struct { long long id, round, start, wins; } event_t;

static void save_event(const event_t *ev)
{
    char text[256], path[1100];
    int n = snprintf(text, sizeof(text), "{\"id\": %lld, \"round\": %lld, \"start\": %lld, \"wins\": %lld}", ev->id, ev->round, ev->start, ev->wins);
    path_in_dir(path, sizeof(path), "event.json");
    write_file_atomic(path, text, (size_t)n);
}

static event_t load_event(void)
{
    event_t ev = { 0, 0, 0, 0 };
    char path[1100];
    path_in_dir(path, sizeof(path), "event.json");
    size_t len = 0;
    char *text = read_file(path, &len);
    jv *o = text ? jparse(text, len) : NULL;
    bool ok = o && jint(jget(o, "id"), &ev.id) && jint(jget(o, "round"), &ev.round) && jint(jget(o, "start"), &ev.start) &&
              jint(jget(o, "wins"), &ev.wins);
    jfree(o);
    free(text);
    if (!ok) {
        ev = (event_t){ 1, 0, (long long)time(NULL), 0 };
        save_event(&ev);
    }
    if (ev.round < 0 || ev.round >= (long long)NELEM(EVENT_ROUNDS)) ev.round = 0;
    return ev;
}

static void fmt_mmddyy(long long t, char out[16])
{
    time_t tt = (time_t)t;
    struct tm tm;
    localtime_r(&tt, &tm);
    strftime(out, 16, "%m%d%y", &tm);
}

/* ------------------------------------------------------------------------------------------------------------ handlers */

/* SC_CONNECT_V3 (0x317) payload, after the result byte. Layout from CScNet::API_SS2012_SC_CONNECT_V3:
 * 0 u8 flag, 1 u8, 2 u8, 3 u8 (nonzero = alt path), 4 100B, 104 10B, 114 10B, 124 u32,
 * 128 u32 server confirm time (0 = skip), 132 u32 server unix time (base of the league countdown), 136 u8 rate count + rates,
 * 137 u8, 138 u32 league group, 142 u8, 143 pad, 144 u8, 145 u32, 149 u32, 153 u8, 154 10B, 164 48B,
 * 212 48B club name (empty = keep local), 260 u32 cash. */
static void h_connect_v3(const uint8_t *body, size_t blen, buf_t *out)
{
    (void)body; (void)blen;
    g_cup_n = 0;
    b_zero(out, SS_PAD);
    uint8_t *p = out->err ? NULL : out->p + out->n - SS_PAD;
    if (!p) return;
    put_u32(p + 132, (uint32_t)time(NULL));
    p[144] = 1;   /* 0 = "last season's reward unclaimed" -> CS 0x318 + league-end reward popup on every visit */
    /* Event match on: byte 3 -> CDataMgr::SetEventMatch, then 100B name, 10B start date, 10B end date (MMDDYY). */
    event_t ev = load_event();
    char d1[16], d2[16];
    fmt_mmddyy(ev.start, d1);
    fmt_mmddyy(ev.start + 7 * 86400LL, d2);
    p[3] = 1;
    put_cstr(p + 4, SS_EVENT_NAME, 100);
    put_cstr(p + 104, d1, 10);
    put_cstr(p + 114, d2, 10);
    put_u32(p + 260, (uint32_t)(int32_t)SS_STARS);
}

/* CS_UPLOAD_TEAM_DATA (0xd00/0xd02): 7-byte header, u16 blob length at 7, then a 2000-byte buffer at 9 holding the team blob
 * (starts with the 48-byte club name). The blob is kept as the template for computer opponents. */
static void h_upload_team(const uint8_t *body, size_t blen, buf_t *out)
{
    if (blen >= 9) {
        size_t ln = get_u16(body + 7);
        size_t have = blen - 9 < ln ? blen - 9 : ln;
        if (ln > 48 && ln <= SS_BLOB_MAX && have == ln) {
            char path[1100];
            path_in_dir(path, sizeof(path), "my_team.bin");
            FILE *f = fopen(path, "wb");
            if (f) { fwrite(body + 9, 1, ln, f); fclose(f); }
            else tl_log_line("ss2012: cannot write %s (errno %d)", path, errno);
        }
        size_t nl = blen - 9 < 48 ? blen - 9 : 48;
        const uint8_t *nm = body + 9;
        size_t z = 0;
        while (z < nl && nm[z]) z++;
        char name[SS_NAME];
        utf8_sanitize(nm, z, name, sizeof(name));
        if (name[0] && printable(name)) set_my_name(name);
    }
    b_zero(out, SS_PAD);
}

/* SC_GET_CUP_MATCH_V1 (0xd09). The client asks 5 times, one opponent each: 48B name, u8, u8 (stored minus 1), u8, u8, u8, u8,
 * 20B, u16 team blob length (0 = network error), 2000-byte buffer holding the team blob. */
static void h_cup_match(const uint8_t *body, size_t blen, buf_t *out)
{
    (void)body; (void)blen;
    unsigned idx = g_cup_n % NELEM(CUP_RIVALS);
    g_cup_n = idx + 1;
    const char *name = CUP_RIVALS[idx];
    static uint8_t blob[SS_BLOB_MAX];
    size_t len = opponent_blob(name, blob);
    b_cstr(out, name, 48);
    uint8_t six[6] = { (uint8_t)(idx % 8), 1, 0, 0, 0, 0 };
    b_put(out, six, 6);
    b_zero(out, 20);
    b_blob2000(out, blob, len);
    b_zero(out, 64);
}

static int team_cmp(const void *a, const void *b)
{
    const team_t *x = a, *y = b;
    long long px = points(x), py = points(y);
    if (px != py) return px > py ? -1 : 1;
    long long gx = x->gf - x->ga, gy = y->gf - y->ga;
    if (gx != gy) return gx > gy ? -1 : 1;
    if (x->gf != y->gf) return x->gf > y->gf ? -1 : 1;
    return strcmp(x->name, y->name);
}

/* emblem: the club's index in RIVALS + [my_name] (mod 8), else 0 */
static unsigned emblem_of(const league_t *st, const char *name)
{
    for (size_t i = 0; i < NELEM(RIVALS); i++) if (!strcmp(RIVALS[i], name)) return (unsigned)(i % 8);
    if (!strcmp(st->my_name, name)) return NELEM(RIVALS) % 8;
    return 0;
}

/* SC_GET_LEAGUE_MATCH_V2 (0x70b): 0 48B next-opponent name, 48 u8, 49 u8 (stored minus 1, must be >= 1), 50 20B,
 * 70..74 five u8, 75 10B, 85 10B, 95 u32 season end (unix), 99 u8 event count (0 here), 100 u8 club count (<= 9) + per club
 * 71 bytes: 48B name, u32 points, u32 goal diff, u32 W, u32 D, u32 L, u8 flag, u8 emblem, u8 rank. */
static void h_league_v2(const uint8_t *body, size_t blen, buf_t *out)
{
    (void)body; (void)blen;
    league_t *st = load_state();
    int played = st->nres;
    b_cstr(out, played < st->nsched ? st->sched[played] : "", 48);
    b_u8(out, 0); b_u8(out, 1);
    b_zero(out, 20);
    b_zero(out, 5);
    b_zero(out, 20);
    /* The client shows this as hh:mm:ss with no days, so count down to the next daily update (midnight) instead of the real
     * season end; the season itself still runs on st->end. */
    long long nm = next_midnight();
    b_u32(out, (uint32_t)(st->end < nm ? st->end : nm));
    b_u8(out, 0);
    team_t rows[SS_MAX_TEAM];
    int n = st->nteam;
    memcpy(rows, st->team, (size_t)n * sizeof(team_t));
    qsort(rows, (size_t)n, sizeof(team_t), team_cmp);
    b_u8(out, (unsigned)n);
    for (int rank = 0; rank < n; rank++) {
        const team_t *t = &rows[rank];
        b_cstr(out, t->name, 48);
        b_u32(out, (uint32_t)points(t));
        b_u32(out, (uint32_t)(t->gf - t->ga));
        b_u32(out, (uint32_t)t->w);
        b_u32(out, (uint32_t)t->d);
        b_u32(out, (uint32_t)t->l);
        b_u8(out, 0);
        b_u8(out, emblem_of(st, t->name));
        b_u8(out, (unsigned)(rank + 1));
    }
    b_zero(out, 64);
}

/* SC_GET_LEAGUE_MATCH_CALENDAR (0x70d): u8 matches in season, u8 n + n * {48B opponent, u8 state (2 win / 1 draw / 0 loss),
 * u8 unused, u32 score}. */
static void h_league_calendar(const uint8_t *body, size_t blen, buf_t *out)
{
    (void)body; (void)blen;
    league_t *st = load_state();
    b_u8(out, (unsigned)st->nsched);
    b_u8(out, (unsigned)st->nres);
    for (int i = 0; i < st->nres; i++) {
        const res_t *r = &st->res[i];
        b_cstr(out, r->opp, 48);
        b_u8(out, (unsigned)r->state); b_u8(out, 0);
        b_u32(out, (uint32_t)(r->my & 0xff) | (uint32_t)(r->their & 0xff) << 8);
    }
    b_zero(out, 64);
}

static void tally(league_t *st, const char *name, long long gf, long long ga)
{
    team_t *t = find_team(st, name, true);
    if (!t) return;
    t->gf += gf; t->ga += ga;
    if (gf > ga) t->w++; else if (gf == ga) t->d++; else t->l++;
}

/* Apply a finished league match (my goals, their goals) and simulate the other clubs' round. */
static void record_result(int my, int their)
{
    league_t *st = load_state();
    int played = st->nres;
    if (played >= st->nsched || st->nres >= SS_MAX_RES) return;
    char opp[SS_NAME];
    snprintf(opp, sizeof(opp), "%s", st->sched[played]);
    res_t *r = &st->res[st->nres++];
    snprintf(r->opp, sizeof(r->opp), "%s", opp);
    r->state = my > their ? 2 : my == their ? 1 : 0;   /* same codes as CS 0x706 */
    r->my = my; r->their = their;
    tally(st, st->my_name, my, their);
    tally(st, opp, their, my);
    const char *others[NELEM(RIVALS)];
    int no = 0;
    for (size_t i = 0; i < NELEM(RIVALS); i++) if (strcmp(RIVALS[i], opp)) others[no++] = RIVALS[i];
    rng_t *g = global_rng();
    for (int i = no - 1; i > 0; i--) { int j = rng_randint(g, 0, i); const char *t = others[i]; others[i] = others[j]; others[j] = t; }
    for (int i = 0; i + 1 < no; i += 2) {
        const char *a = others[i], *b = others[i + 1];
        int ga = rng_randint(g, 0, (int)rint(4 * strength_of(a)));   /* stronger clubs score more */
        int gb = rng_randint(g, 0, (int)rint(4 * strength_of(b)));
        tally(st, a, ga, gb);
        tally(st, b, gb, ga);
    }
    save_state(st);
    tl_log_line("ss2012:    league result vs %s: %d-%d", opp, my, their);
}

/* SC_GET_LEAGUE_MATCH_CONFIRM_V1 (0xd0b), sent before a league match starts: u32 match id, u8, 8B token, u16 opponent blob
 * length (0 = network error), 2000-byte buffer with the opponent team blob. The client echoes id / byte / token in 0x706. */
static void h_league_confirm(const uint8_t *body, size_t blen, buf_t *out)
{
    (void)body; (void)blen;
    league_t *st = load_state();
    int played = st->nres;
    char opp[SS_NAME];
    snprintf(opp, sizeof(opp), "%s", played < st->nsched ? st->sched[played] : RIVALS[0]);
    long long match_id = st->season * 1000 + played + 1;
    static uint8_t blob[SS_BLOB_MAX];
    size_t len = opponent_blob(opp, blob);
    b_u32(out, (uint32_t)match_id);
    b_put(out, "\x01" "LEAGUE\0\0", 9);
    b_blob2000(out, blob, len);
    b_zero(out, 64);
    tl_log_line("ss2012:    league match %lld vs %s", match_id, opp);
}

/* CS_BEFORE_MATCH_RESULT (0x706): u32 match id, u8 outcome (2 win / 1 draw / 0 loss), u8 my goals, u8 their goals, u8 echo,
 * 8B echo token. Only league ids are recorded. */
static void h_match_result(const uint8_t *body, size_t blen, buf_t *out)
{
    if (blen >= 7) {
        uint32_t match_id = get_u32(body);
        int outcome = body[4], my = body[5], their = body[6];
        tl_log_line("ss2012:    match result id %u: outcome %d, %d-%d", match_id, outcome, my, their);
        league_t *st = load_state();
        if ((long long)match_id == st->season * 1000 + st->nres + 1) record_result(my, their);
    }
    b_zero(out, 64);
}

/* SC_GET_EVENT_LIST (0xc01): u32 event id, u8 current round 1-based, u8, 4B + 4 u16 + 2B + 3 u8 (reward struct),
 * u8 n + n * 100B round names, u8, 48B current opponent, u16 wins, 4 u8, u8 m + m * {48B club, u16 emblem}. */
static void h_event_list(const uint8_t *body, size_t blen, buf_t *out)
{
    (void)body; (void)blen;
    event_t ev = load_event();
    load_state();
    int rnd = (int)ev.round;
    b_u32(out, (uint32_t)ev.id);
    b_u8(out, (unsigned)(rnd + 1)); b_u8(out, 0);
    b_zero(out, 4 + 8 + 2 + 3);
    b_u8(out, NELEM(EVENT_ROUNDS));
    for (size_t i = 0; i < NELEM(EVENT_ROUNDS); i++) b_cstr(out, EVENT_ROUNDS[i], 100);
    b_u8(out, 1);
    /* The bracket: 5 slots; the 48B name picks the current opponent. */
    b_cstr(out, EVENT_RIVALS[rnd], 48);
    b_u16(out, (unsigned)ev.wins);
    b_u8(out, 1); b_u8(out, 1); b_u8(out, 1); b_u8(out, 1);
    b_u8(out, NELEM(EVENT_RIVALS));
    for (size_t i = 0; i < NELEM(EVENT_RIVALS); i++) { b_cstr(out, EVENT_RIVALS[i], 48); b_u16(out, (unsigned)((i + 3) % 8)); }
    b_zero(out, 64);
    tl_log_line("ss2012:    event %lld round %d vs %s", ev.id, rnd + 1, EVENT_RIVALS[rnd]);
}

static long long event_mid(const event_t *ev) { return 900000 + ev->id * 10 + ev->round; }

/* SC_GET_EVENT_TEAM_DATA_V1: u32 match id (echoed in the result), u16 blob length (0 = error), 2000B opponent team blob. */
static void h_event_team(const uint8_t *body, size_t blen, buf_t *out)
{
    (void)body; (void)blen;
    event_t ev = load_event();
    static uint8_t blob[SS_BLOB_MAX];
    size_t len = opponent_blob(EVENT_RIVALS[ev.round], blob);
    b_u32(out, (uint32_t)event_mid(&ev));
    b_blob2000(out, blob, len);
    b_zero(out, 64);
}

/* CS_PUT_EVENT_RESULT: u32 match id, u8 outcome (2 win / 1 draw / 0 loss). SC: u32 Stars (-> CDataMgr::SetCash).
 * A win moves to the next round; a loss or draw resets to round 1; winning the final starts a new event. */
static void h_event_result(const uint8_t *body, size_t blen, buf_t *out)
{
    if (blen >= 5) {
        uint32_t mid = get_u32(body);
        int outcome = body[4];
        event_t ev = load_event();
        if ((long long)mid == event_mid(&ev)) {
            if (outcome == 2) {
                ev.wins++;
                ev.round++;
                if (ev.round >= (long long)NELEM(EVENT_ROUNDS)) {
                    tl_log_line("ss2012:    event %lld won!", ev.id);
                    ev = (event_t){ ev.id + 1, 0, (long long)time(NULL), 0 };
                }
            } else {   /* the game's own rule: "Event match will be reset upon a tie or loss" */
                ev.round = 0;
                ev.wins = 0;
            }
            save_event(&ev);
        }
        tl_log_line("ss2012:    event result %u: outcome %d -> round %lld", mid, outcome, ev.round + 1);
    }
    b_u32(out, (uint32_t)(int32_t)SS_STARS);
    b_zero(out, 64);
}

typedef void (*handler_fn)(const uint8_t *body, size_t blen, buf_t *out);
static const struct { unsigned cmd; handler_fn fn; } HANDLERS[] = {
    { 0xc00, h_event_list }, { 0xd04, h_event_team }, { 0xc04, h_event_result }, { 0x316, h_connect_v3 },
    { 0xd0a, h_league_confirm }, { 0x706, h_match_result }, { 0xd00, h_upload_team }, { 0xd02, h_upload_team },
    { 0x70a, h_league_v2 }, { 0x70c, h_league_calendar }, { 0xd08, h_cup_match },
};

/* ------------------------------------------------------------------------------------------------------------ connection */

static bool recv_exact(int fd, uint8_t *p, size_t n)
{
    while (n) {
        ssize_t r = recv(fd, p, n, 0);
        if (r < 0 && errno == EINTR) continue;
        if (r <= 0) return false;
        p += r; n -= (size_t)r;
    }
    return true;
}

static bool send_all(int fd, const uint8_t *p, size_t n)
{
#ifdef MSG_NOSIGNAL
    const int flags = MSG_NOSIGNAL;
#else
    const int flags = 0;   /* Apple: SO_NOSIGPIPE is set on the socket */
#endif
    while (n) {
        ssize_t r = send(fd, p, n, flags);
        if (r < 0 && errno == EINTR) continue;
        if (r <= 0) return false;
        p += r; n -= (size_t)r;
    }
    return true;
}

static void *serve(void *arg)
{
    int fd = (int)(intptr_t)arg;
    uint8_t *body = malloc(65536);
    const char *why = "closed";
    while (body) {
        uint8_t hdr[4];
        if (!recv_exact(fd, hdr, 4)) break;
        unsigned ln = get_u16(hdr), cmd = get_u16(hdr + 2);
        size_t blen = ln > 4 ? ln - 4 : 0;
        if (blen && !recv_exact(fd, body, blen)) break;
        char hex[2 * 32 + 1];
        size_t hn = blen < 32 ? blen : 32;
        for (size_t i = 0; i < hn; i++) snprintf(hex + 2 * i, 3, "%02x", body[i]);
        hex[2 * hn] = 0;
        tl_log_line("ss2012: <- cmd 0x%x len %u %s%s", cmd, ln, hex, blen > 32 ? ".." : "");

        buf_t pkt = { 0 };
        b_zero(&pkt, 4);
        b_u8(&pkt, 0);   /* result: ok */
        handler_fn fn = NULL;
        for (size_t i = 0; i < NELEM(HANDLERS); i++) if (HANDLERS[i].cmd == cmd) fn = HANDLERS[i].fn;
        pthread_mutex_lock(&g_lock);
        if (fn) fn(body, blen, &pkt); else b_zero(&pkt, SS_PAD);
        pthread_mutex_unlock(&g_lock);
        if (pkt.err || pkt.n > 0xffff) { free(pkt.p); why = "reply too large / out of memory"; break; }
        unsigned rcmd = (cmd + 1) & 0xffff;
        pkt.p[0] = (uint8_t)pkt.n; pkt.p[1] = (uint8_t)(pkt.n >> 8);
        pkt.p[2] = (uint8_t)rcmd; pkt.p[3] = (uint8_t)(rcmd >> 8);
        bool ok = send_all(fd, pkt.p, pkt.n);
        if (ok) tl_log_line("ss2012:   -> cmd 0x%x len %zu", rcmd, pkt.n);
        free(pkt.p);
        if (!ok) { why = "send failed"; break; }
    }
    tl_log_line("ss2012: disconnect (%s)", why);
    free(body);
    close(fd);
    return NULL;
}

int husk_ss2012_connect(uint32_t ipv4_be, uint16_t port_host_order)
{
    if (port_host_order != HUSK_SS2012_PORT) return -1;
    int sv[2];
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) != 0) { tl_log_line("ss2012: socketpair failed (errno %d)", errno); return -1; }
    for (int i = 0; i < 2; i++) {
        fcntl(sv[i], F_SETFD, FD_CLOEXEC);
#ifdef SO_NOSIGPIPE
        int one = 1;
        setsockopt(sv[i], SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof(one));
#endif
    }

    pthread_mutex_lock(&g_lock);
    char tmp[1024];
    const char *dir = tl_path_resolve(SS_STATE_DIR, tmp, sizeof(tmp));
    snprintf(g_dir, sizeof(g_dir), "%s", dir ? dir : SS_STATE_DIR);
    mkdir_p(g_dir);
    pthread_mutex_unlock(&g_lock);

    pthread_attr_t attr;
    pthread_t th;
    pthread_attr_init(&attr);
    pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);
    int rc = pthread_create(&th, &attr, serve, (void *)(intptr_t)sv[1]);
    pthread_attr_destroy(&attr);
    if (rc != 0) {
        tl_log_line("ss2012: thread start failed (%d)", rc);
        close(sv[0]); close(sv[1]);
        return -1;
    }
    const uint8_t *a = (const uint8_t *)&ipv4_be;
    tl_log_line("ss2012: connect %u.%u.%u.%u:%u -> in-process server (state in %s)", a[0], a[1], a[2], a[3], port_host_order, g_dir);
    return sv[0];
}
