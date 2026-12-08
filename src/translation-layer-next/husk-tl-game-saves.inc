/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * Offline top-ups of a few dead-server games' currencies, in their own save files, before the app starts (included by
 * husk-tl-dvm-android.c; tl_game_saves_prepare runs from tl_javaapp_start once the app's folders exist).
 *
 * Triniti's Call of Mini games (Android, Unity IL2CPP, 2020 "all IAP free" re-release) keep their money in a local save that
 * the game reads straight back, with no checksum (formats from the Call of Mini revival notes, SERIES_NOTES.md):
 *   - Zombies 4.4.2 (com.trinitigame.callofminiandroidnew): files/CallMini_New.save = .NET BinaryWriter.Write(string): a 7-bit
 *     varint byte length, then UTF-8 text whose every character was XORed with 0x47 (GameState::GameSaveStringEncipher).
 *     The text is INI: "[Save]" then "Cash = 3000", "Crystal = 0".
 *   - Zombies 2 2.2.2 (com.trinitigame.android.callofminizombies2): files/<md5("CoMZ2")>.bytes = Base64(XXTEA(UTF-8 of the
 *     text with every character XORed with 0x11), key "in0yt@n5#f.o71[") with Triniti's layout (the byte length as a last
 *     word). Lines "Cash = ", "Crystal = ", "Voucher = ".
 *   - Sniper 1.3.4 (com.trinitigame.callofminisnipernew): files/Documents/gamedata.xml, <Player TotalCash=".." TotalGod="..">.
 *   - Dino Hunter 3.2.5 (com.trinitigame.android.callofminidinohunter): files/Documents/gamedata.xml, Base64 XXTEA of XML,
 *     <gamedata gold=".." crystal=".."> (gs_dino).
 * Each value is raised to the target when it is lower, at every start (so spending is topped up again next time); a value
 * that is higher, or a save the format does not match, is left alone. The first change keeps a copy (<name>.husk-orig).
 * Unity keeps them in Application.persistentDataPath: the external files folder, or the private one; both are looked at.
 */
#include <limits.h>
#include <stdint.h>
#ifndef PATH_MAX
#define PATH_MAX 1024
#endif

#define GS_CASH 999999
#define GS_CRYSTAL 99999
#define GS_VOUCHER 9999

static char *gs_read(const char *path, size_t *n)
{
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    char *b = NULL;
    if (fseek(f, 0, SEEK_END) == 0) {
        long sz = ftell(f);
        if (sz > 0 && sz < (8 << 20) && fseek(f, 0, SEEK_SET) == 0 && (b = malloc((size_t)sz + 1))) {
            if (fread(b, 1, (size_t)sz, f) != (size_t)sz) { free(b); b = NULL; }
            else { b[sz] = 0; *n = (size_t)sz; }
        }
    }
    fclose(f);
    return b;
}
static bool gs_write(const char *path, const void *data, size_t n)
{
    char keep[PATH_MAX], tmp[PATH_MAX];
    snprintf(keep, sizeof(keep), "%s.husk-orig", path);
    if (access(keep, F_OK) != 0) {                       /* the game's own file, once */
        size_t on = 0; char *o = gs_read(path, &on);
        if (o) { FILE *k = fopen(keep, "wb"); if (k) { fwrite(o, 1, on, k); fclose(k); } free(o); }
    }
    snprintf(tmp, sizeof(tmp), "%s.husk-tmp", path);
    FILE *f = fopen(tmp, "wb");
    if (!f) return false;
    bool ok = fwrite(data, 1, n, f) == n;
    ok = fclose(f) == 0 && ok;
    if (ok) ok = rename(tmp, path) == 0;
    if (!ok) unlink(tmp);
    return ok;
}

/* UTF-8 text with every code point XORed by k (the games XOR .NET chars, then write UTF-8) */
static char *gs_xor_utf8(const unsigned char *s, size_t n, unsigned k, size_t *outn)
{
    char *o = malloc(n * 2 + 8);
    if (!o) return NULL;
    size_t i = 0, w = 0;
    while (i < n) {
        uint32_t c = s[i];
        int len = c < 0x80 ? 1 : (c >> 5) == 6 ? 2 : (c >> 4) == 14 ? 3 : (c >> 3) == 30 ? 4 : 0;
        if (!len || i + (size_t)len > n) { free(o); return NULL; }
        if (len > 1) { c &= 0x7F >> len; for (int j = 1; j < len; j++) c = (c << 6) | (s[i + (size_t)j] & 0x3F); }
        i += (size_t)len;
        c ^= k;
        if (c < 0x80) o[w++] = (char)c;
        else if (c < 0x800) { o[w++] = (char)(0xC0 | (c >> 6)); o[w++] = (char)(0x80 | (c & 0x3F)); }
        else { o[w++] = (char)(0xE0 | (c >> 12)); o[w++] = (char)(0x80 | ((c >> 6) & 0x3F)); o[w++] = (char)(0x80 | (c & 0x3F)); }
    }
    o[w] = 0;
    *outn = w;
    return o;
}

/* "Key = <number>" at the start of a line: raised to want when lower. Returns a new text (or NULL: no change). */
static char *gs_ini_raise(const char *t, const char *key, long want, bool *found)
{
    size_t kl = strlen(key);
    for (const char *p = t; p && *p; p = strchr(p, '\n') ? strchr(p, '\n') + 1 : NULL) {
        if (strncmp(p, key, kl) || strncmp(p + kl, " = ", 3)) continue;
        *found = true;
        const char *v = p + kl + 3, *e = v;
        while (*e && *e != '\r' && *e != '\n') e++;
        char num[32]; size_t vl = (size_t)(e - v);
        if (vl >= sizeof(num)) return NULL;
        memcpy(num, v, vl); num[vl] = 0;
        char *end; long cur = strtol(num, &end, 10);
        if (end == num || *end || cur >= want) return NULL;
        size_t tl = strlen(t);
        char *o = malloc(tl + 32);
        if (!o) return NULL;
        size_t pre = (size_t)(v - t);
        memcpy(o, t, pre);
        int k = snprintf(o + pre, 32, "%ld", want);
        strcpy(o + pre + (size_t)k, e);
        return o;
    }
    return NULL;
}
/* all three keys; returns the new text (NULL: nothing to change); *found counts the keys seen */
static char *gs_ini_topup(const char *t, const char *const *keys, const long *want, int nk, int *found)
{
    char *cur = NULL;
    for (int i = 0; i < nk; i++) {
        bool f = false;
        char *n = gs_ini_raise(cur ? cur : t, keys[i], want[i], &f);
        if (f) (*found)++;
        if (n) { free(cur); cur = n; }
    }
    return cur;
}

/* ---- XXTEA, Triniti's layout (XXTEAUtils: the plain length appended as a last word; key bytes zero-padded to 4 words) */
#define GS_MX (((z >> 5) ^ (y << 2)) + ((y >> 3) ^ (z << 4))) ^ ((s ^ y) + (k[(p & 3) ^ e] ^ z))
static void gs_key(const char *key, uint32_t k[4])
{
    unsigned char kb[16] = { 0 };
    size_t kl = strlen(key); if (kl > 16) kl = 16;
    memcpy(kb, key, kl);
    for (int i = 0; i < 4; i++) k[i] = (uint32_t)kb[4 * i] | (uint32_t)kb[4 * i + 1] << 8 | (uint32_t)kb[4 * i + 2] << 16 | (uint32_t)kb[4 * i + 3] << 24;
}
static unsigned char *gs_xxtea_dec(const unsigned char *d, size_t n, const char *key, size_t *outn)
{
    if (n < 8 || n % 4) return NULL;
    uint32_t nw = (uint32_t)(n / 4), *v = malloc(n), k[4];
    if (!v) return NULL;
    for (uint32_t i = 0; i < nw; i++) v[i] = (uint32_t)d[4 * i] | (uint32_t)d[4 * i + 1] << 8 | (uint32_t)d[4 * i + 2] << 16 | (uint32_t)d[4 * i + 3] << 24;
    gs_key(key, k);
    uint32_t last = nw - 1, y = v[0], z, s, e, p, q = 6 + 52 / nw;
    s = q * 0x9E3779B9u;
    while (s) {
        e = (s >> 2) & 3;
        for (p = last; p > 0; p--) { z = v[p - 1]; y = v[p] -= GS_MX; }
        z = v[last]; y = v[0] -= GS_MX;
        s -= 0x9E3779B9u;
    }
    uint32_t len = v[last];
    if (len > last * 4) { free(v); return NULL; }
    unsigned char *o = malloc((size_t)len + 1);
    if (o) { for (uint32_t i = 0; i < len; i++) o[i] = (unsigned char)(v[i / 4] >> (8 * (i % 4))); o[len] = 0; *outn = len; }
    free(v);
    return o;
}
static unsigned char *gs_xxtea_enc(const unsigned char *d, size_t n, const char *key, size_t *outn)
{
    uint32_t nw = (uint32_t)((n + 3) / 4) + 1, *v = calloc(nw, 4), k[4];
    if (!v || !n) { free(v); return NULL; }
    for (size_t i = 0; i < n; i++) v[i / 4] |= (uint32_t)d[i] << (8 * (i % 4));
    v[nw - 1] = (uint32_t)n;
    gs_key(key, k);
    uint32_t last = nw - 1, z = v[last], y, s = 0, e, p, q = 6 + 52 / nw;
    while (q-- > 0) {
        s += 0x9E3779B9u; e = (s >> 2) & 3;
        for (p = 0; p < last; p++) { y = v[p + 1]; z = v[p] += GS_MX; }
        y = v[0]; z = v[last] += GS_MX;
    }
    unsigned char *o = malloc((size_t)nw * 4);
    if (o) { for (uint32_t i = 0; i < nw * 4; i++) o[i] = (unsigned char)(v[i / 4] >> (8 * (i % 4))); *outn = (size_t)nw * 4; }
    free(v);
    return o;
}
#undef GS_MX

static const char gs_b64[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
static unsigned char *gs_unb64(const char *s, size_t n, size_t *outn)
{
    unsigned char *o = malloc(n / 4 * 3 + 4);
    if (!o) return NULL;
    uint32_t acc = 0; int bits = 0; size_t w = 0;
    for (size_t i = 0; i < n; i++) {
        char c = s[i];
        if (c == '=' || c == '\r' || c == '\n' || c == ' ') continue;
        const char *q = strchr(gs_b64, c);
        if (!q || !c) { free(o); return NULL; }
        acc = (acc << 6) | (uint32_t)(q - gs_b64); bits += 6;
        if (bits >= 8) { bits -= 8; o[w++] = (unsigned char)(acc >> bits); }
    }
    *outn = w;
    return o;
}
static char *gs_b64enc(const unsigned char *d, size_t n, size_t *outn)
{
    char *o = malloc((n + 2) / 3 * 4 + 1);
    if (!o) return NULL;
    size_t w = 0;
    for (size_t i = 0; i < n; i += 3) {
        uint32_t v = (uint32_t)d[i] << 16 | (i + 1 < n ? (uint32_t)d[i + 1] << 8 : 0) | (i + 2 < n ? d[i + 2] : 0);
        o[w++] = gs_b64[v >> 18]; o[w++] = gs_b64[(v >> 12) & 63];
        o[w++] = i + 1 < n ? gs_b64[(v >> 6) & 63] : '=';
        o[w++] = i + 2 < n ? gs_b64[v & 63] : '=';
    }
    o[w] = 0; *outn = w;
    return o;
}

static const char *const gs_keys3[] = { "Cash", "Crystal", "Voucher" };
static const long gs_want3[] = { GS_CASH, GS_CRYSTAL, GS_VOUCHER };

/* Call of Mini Zombies: varint length + XOR 0x47 UTF-8 */
static int gs_comz(const char *path)
{
    size_t n = 0; unsigned char *d = (unsigned char *)gs_read(path, &n);
    if (!d) return -1;
    int rc = 0;
    uint32_t len = 0; int shift = 0; size_t i = 0;
    while (i < n && i < 5) { unsigned b = d[i++]; len |= (uint32_t)(b & 0x7F) << shift; shift += 7; if (!(b & 0x80)) break; }
    char *t = NULL, *nt = NULL; size_t tn = 0, bn = 0; int found = 0;
    if (i + len == n && (t = gs_xor_utf8(d + i, len, 0x47, &tn)) && strstr(t, "[Save]")
        && (nt = gs_ini_topup(t, gs_keys3, gs_want3, 2, &found))) {
        char *body = gs_xor_utf8((unsigned char *)nt, strlen(nt), 0x47, &bn);
        unsigned char *out = body ? malloc(bn + 5) : NULL;
        if (out) {
            size_t w = 0; uint32_t m = (uint32_t)bn;
            do { unsigned char b = m & 0x7F; m >>= 7; out[w++] = b | (m ? 0x80 : 0); } while (m);
            memcpy(out + w, body, bn);
            rc = gs_write(path, out, w + bn) ? 1 : -2;
        }
        free(out); free(body);
    } else if (!t || !found) rc = -3;
    free(nt); free(t); free(d);
    return rc;
}
/* Call of Mini Zombies 2: Base64(XXTEA(XOR 0x11 UTF-8)) */
static int gs_comz2(const char *path)
{
    static const char key[] = "in0yt@n5#f.o71[";
    size_t n = 0; char *d = gs_read(path, &n);
    if (!d) return -1;
    int rc = -3;
    size_t rn = 0, pn = 0, tn = 0;
    unsigned char *raw = gs_unb64(d, n, &rn), *plain = raw ? gs_xxtea_dec(raw, rn, key, &pn) : NULL;
    char *t = plain ? gs_xor_utf8(plain, pn, 0x11, &tn) : NULL;
    int found = 0;
    if (t && strstr(t, "Cash = ")) {
        rc = 0;
        char *nt = gs_ini_topup(t, gs_keys3, gs_want3, 3, &found);
        if (nt) {
            size_t bn = 0, en = 0, on = 0;
            char *body = gs_xor_utf8((unsigned char *)nt, strlen(nt), 0x11, &bn);
            unsigned char *enc = body ? gs_xxtea_enc((unsigned char *)body, bn, key, &en) : NULL;
            char *out = enc ? gs_b64enc(enc, en, &on) : NULL;
            /* the write must read back to the same text */
            size_t r2 = 0, p2 = 0, t2 = 0;
            unsigned char *raw2 = out ? gs_unb64(out, on, &r2) : NULL, *pl2 = raw2 ? gs_xxtea_dec(raw2, r2, key, &p2) : NULL;
            char *back = pl2 ? gs_xor_utf8(pl2, p2, 0x11, &t2) : NULL;
            rc = back && !strcmp(back, nt) ? (gs_write(path, out, on) ? 1 : -2) : -4;
            free(back); free(pl2); free(raw2); free(out); free(enc); free(body); free(nt);
        }
    }
    free(t); free(plain); free(raw); free(d);
    return rc;
}
/* attribute name="<number>" in the first <tag ...> element: raised when lower */
static char *gs_xml_raise(const char *t, const char *tag, const char *attr, long want, bool *found)
{
    char open[64], pat[64];
    snprintf(open, sizeof(open), "<%s ", tag);
    snprintf(pat, sizeof(pat), " %s=\"", attr);
    const char *el = strstr(t, open);
    if (!el) return NULL;
    const char *end = strchr(el, '>'), *a = strstr(el, pat);
    if (!end || !a || a > end) return NULL;
    *found = true;
    const char *v = a + strlen(pat), *q = strchr(v, '"');
    if (!q || q > end) return NULL;
    char num[32]; size_t vl = (size_t)(q - v);
    if (vl >= sizeof(num)) return NULL;
    memcpy(num, v, vl); num[vl] = 0;
    char *e; long cur = strtol(num, &e, 10);
    if (e == num || *e || cur >= want) return NULL;
    size_t tl = strlen(t); char *o = malloc(tl + 32);
    if (!o) return NULL;
    size_t pre = (size_t)(v - t);
    memcpy(o, t, pre);
    int k = snprintf(o + pre, 32, "%ld", want);
    strcpy(o + pre + (size_t)k, q);
    return o;
}
/* Call of Mini Sniper: plain XML */
static int gs_sniper(const char *path)
{
    size_t n = 0; char *d = gs_read(path, &n);
    if (!d) return -1;
    if (strlen(d) != n) { free(d); return -3; }
    bool f1 = false, f2 = false;
    char *a = gs_xml_raise(d, "Player", "TotalCash", GS_CASH, &f1);
    char *b = gs_xml_raise(a ? a : d, "Player", "TotalGod", GS_CRYSTAL, &f2);
    int rc = !f1 && !f2 ? -3 : 0;
    const char *out = b ? b : a;
    if (out) rc = gs_write(path, out, strlen(out)) ? 1 : -2;
    free(b); free(a); free(d);
    return rc;
}

/* Call of Mini Dino Hunter: files/Documents/gamedata.xml = Base64 (one line) of XXTEA (Triniti's layout, key
 * "fuckbreakitandbethesuperman": its first 16 bytes) over UTF-8 XML; no XOR, no hash. The root <gamedata gold=".." crystal="..">
 * are the balances; crystaltotalgain / crystaltotalconsume and the black/white list flags (online co-op screening) are left alone. */
static int gs_dino(const char *path)
{
    static const char key[] = "fuckbreakitandbethesuperman";
    size_t n = 0; char *d = gs_read(path, &n);
    if (!d) return -1;
    int rc = -3;
    size_t rn = 0, pn = 0;
    unsigned char *raw = gs_unb64(d, n, &rn), *plain = raw ? gs_xxtea_dec(raw, rn, key, &pn) : NULL;
    if (plain && strlen((char *)plain) == pn && strstr((char *)plain, "<gamedata ")) {
        bool f1 = false, f2 = false;
        char *a = gs_xml_raise((char *)plain, "gamedata", "gold", GS_CASH, &f1);
        char *b = gs_xml_raise(a ? a : (char *)plain, "gamedata", "crystal", GS_CRYSTAL, &f2);
        const char *nt = b ? b : a;
        rc = f1 || f2 ? 0 : -3;
        if (nt) {
            size_t en = 0, on = 0, r2 = 0, p2 = 0;
            unsigned char *enc = gs_xxtea_enc((const unsigned char *)nt, strlen(nt), key, &en);
            char *out = enc ? gs_b64enc(enc, en, &on) : NULL;
            unsigned char *raw2 = out ? gs_unb64(out, on, &r2) : NULL, *back = raw2 ? gs_xxtea_dec(raw2, r2, key, &p2) : NULL;
            rc = back && p2 == strlen(nt) && !memcmp(back, nt, p2) ? (gs_write(path, out, on) ? 1 : -2) : -4;
            free(back); free(raw2); free(out); free(enc);
        }
        free(b); free(a);
    }
    free(plain); free(raw); free(d);
    return rc;
}

static const struct {
    const char *pkg, *file, *game;
    int (*topup)(const char *path);
} k_game_saves[] = {
    { "com.trinitigame.callofminiandroidnew", "CallMini_New.save", "Call of Mini Zombies", gs_comz },
    { "com.trinitigame.android.callofminizombies2", "992bb2814fa9df553f2c3d74fc9d9e8d.bytes", "Call of Mini Zombies 2", gs_comz2 },
    { "com.trinitigame.callofminisnipernew", "Documents/gamedata.xml", "Call of Mini Sniper", gs_sniper },
    { "com.trinitigame.android.callofminidinohunter", "Documents/gamedata.xml", "Call of Mini Dino Hunter", gs_dino },
};

void tl_game_saves_prepare(const char *data, const char *ext, const char *pkg)
{
    if (!data || !pkg) return;
    for (size_t i = 0; i < sizeof(k_game_saves) / sizeof(k_game_saves[0]); i++) {
        if (strcmp(pkg, k_game_saves[i].pkg)) continue;
        char dirs[2][PATH_MAX];
        snprintf(dirs[0], PATH_MAX, "%s/Android/data/%s/files", ext ? ext : "", pkg);
        snprintf(dirs[1], PATH_MAX, "%s/files", data);
        bool any = false;
        for (int d = 0; d < 2; d++) {
            if (d == 0 && !ext) continue;
            char path[PATH_MAX];
            snprintf(path, sizeof(path), "%s/%s", dirs[d], k_game_saves[i].file);
            int rc = k_game_saves[i].topup(path);
            if (rc == -1) continue;
            any = true;
            tl_log_line("saves: %s: %s (%s)", k_game_saves[i].game,
                        rc == 1 ? "currencies topped up (cash 999999, crystals 99999)" : rc == 0 ? "currencies already full"
                        : rc == -2 ? "could not write the save" : "the save is not in the expected format: left alone", path);
        }
        if (!any) tl_log_line("saves: %s: no save yet (the first one is made in play; it is topped up at the next start)", k_game_saves[i].game);
    }
}
