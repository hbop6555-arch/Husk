/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * NativeActivity for 32-bit games in the Java app mode.
 *
 * Husk's framework NativeActivity is a do-nothing shell, so a game whose activity extends it (Football Heroes; every game
 * built on the NDK's native_app_glue) ran its Java side and never started its native one: ANativeActivity_onCreate was
 * never called and the screen stayed black after three frames. Here, once Activity.onCreate has run for an activity that
 * is a NativeActivity -- the point where Android's NativeActivity.onCreate loads its native code -- the 32-bit library's
 * ANativeActivity_onCreate is called with an ANativeActivity laid out in guest memory, and the lifecycle the glue waits
 * for follows: onStart, onResume, the window, the input queue, focus. Touches reach the queue through tl_inq_touch.
 */
#define _DARWIN_C_SOURCE
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "husk-tl-arm32.h"
#include "husk-tl-arm32-x.h"
#include "husk-tl-bionic.h"
#include "husk-tl-dvm-internal.h"
#include "husk-tl-internal.h"
#include "husk-tl-jni.h"

void *tl_nwindow_get(void);
uint32_t tl_a32_global_ref(jobj *o);   /* husk-tl-arm32.c: a handle that stays */

/* ANativeActivityCallbacks: 16 function pointers; their byte offsets */
enum { CB_START = 0, CB_RESUME = 4, CB_FOCUS = 24, CB_WINDOW_CREATED = 28, CB_WINDOW_RESIZED = 32, CB_QUEUE_CREATED = 44, CB_SIZE = 64 };
/* ANativeActivity: callbacks vm env clazz internalDataPath externalDataPath sdkVersion instance assetManager obbPath */
enum { NA_SIZE = 40 };

static uint32_t gstr(const char *s)
{
    if (!s) s = "";
    size_t n = strlen(s) + 1;
    uint32_t p = a32x_malloc((uint32_t)n);
    if (p) memcpy(tl_a32_host(p), s, n);
    return p;
}
static void put32(uint32_t va, uint32_t v) { uint8_t *p = tl_a32_host(va); if (p) memcpy(p, &v, 4); }
static uint32_t get32(uint32_t va) { uint32_t v = 0; uint8_t *p = tl_a32_host(va); if (p) memcpy(&v, p, 4); return v; }

/* a String-returning chain of calls on the activity, or "" */
static const char *java_path(jobj *self, const char *getter, const char *sig, bool null_arg)
{
    jvalue a; a.j = 0; a.l = NULL;
    jvalue f = tl_jni_call(self, getter, sig, null_arg ? &a : NULL);
    if (tl_jni_pending() || !f.l) { tl_jni_clear(); return ""; }
    jvalue s = tl_jni_call(f.l, "getAbsolutePath", "()Ljava/lang/String;", NULL);
    if (tl_jni_pending() || !s.l) { tl_jni_clear(); return ""; }
    const char *t = tl_jni_string(s.l);
    return t ? t : "";
}

static void call_cb(uint32_t cbs, int off, uint32_t act, uint32_t arg)
{
    uint32_t fn = get32(cbs + (uint32_t)off);
    if (fn) tl_a32_call(fn, act, arg, 0, 0);
}

static atomic_bool started, delivered;
static uint32_t g_act, g_cbs;   /* the ANativeActivity and its callbacks, once onCreate has run */
__attribute__((weak)) void tl_javaapp_area_window(bool on);                         /* husk-tl-dvm-android.c */
__attribute__((weak)) bool tl_javaapp_window_area(int *x, int *y, int *w, int *h);
void tl_a32_na_reset(void) { atomic_store(&started, false); atomic_store(&delivered, false); g_act = g_cbs = 0; if (tl_javaapp_area_window) tl_javaapp_area_window(false); }   /* tl_a32_reset: the next game's activity starts again */

static void after_activity_create(jobj *self, const jvalue *args)
{
    (void)args;
    if (!self || atomic_load(&started)) return;
    tl_jclass *na = tl_jni_class("android/app/NativeActivity");
    if (!na || !dvm_instance_of(self, na)) return;
    uint32_t entry = tl_a32_lookup("ANativeActivity_onCreate");
    if (!entry) { tl_log_line("na32: a NativeActivity, but no loaded 32-bit library exports ANativeActivity_onCreate"); return; }
    if (atomic_exchange(&started, true)) return;

    jvalue pk = tl_jni_call(self, "getPackageName", "()Ljava/lang/String;", NULL);
    if (tl_jni_pending()) tl_jni_clear();
    const char *pkg = pk.l && tl_jni_string(pk.l) ? tl_jni_string(pk.l) : "app";
    char obb[300]; snprintf(obb, sizeof(obb), "/sdcard/Android/obb/%s", pkg);

    uint32_t cbs = a32x_malloc(CB_SIZE), act = a32x_malloc(NA_SIZE);
    if (!cbs || !act) { tl_log_line("na32: no guest memory for the activity"); return; }
    memset(tl_a32_host(cbs), 0, CB_SIZE);
    memset(tl_a32_host(act), 0, NA_SIZE);
    void *(*from_java)(void *, void *) = tl_bionic_find("AAssetManager_fromJava");
    put32(act + 0, cbs);
    put32(act + 4, tl_a32_vm_va());
    put32(act + 8, tl_a32_env_va());
    put32(act + 12, tl_a32_global_ref(self));
    put32(act + 16, gstr(java_path(self, "getFilesDir", "()Ljava/io/File;", false)));
    put32(act + 20, gstr(java_path(self, "getExternalFilesDir", "(Ljava/lang/String;)Ljava/io/File;", true)));
    put32(act + 24, 19);
    put32(act + 32, tl_a32_intern_host(from_java ? from_java(tl_jni_env(), NULL) : NULL));
    put32(act + 36, gstr(obb));

    tl_log_line("na32: ANativeActivity_onCreate at %#x for %s", entry, pkg);
    tl_a32_call(entry, act, 0, 0, 0);
    if (tl_jni_pending()) { tl_log_line("na32: a Java exception is pending after onCreate"); tl_jni_clear(); }
    /* The rest waits for Activity.huskResume, as on Android, where onStart/onResume/the window come after the
       activity's onCreate has returned. Delivering them here, inside super.onCreate(), let Football Heroes' engine
       thread run before PROActivity.onCreate reached LoadSharedPreferences(): every preference call threw. */
    g_act = act; g_cbs = cbs;
}

/* Activity.huskResume (the framework's onStart -> onResume driver has run): the lifecycle the glue waits for */
static void after_activity_resume(jobj *self, const jvalue *args)
{
    (void)args;
    uint32_t act = g_act, cbs = g_cbs;
    if (!self || !act || get32(act + 12) == 0) return;
    if (atomic_exchange(&delivered, true)) { call_cb(cbs, CB_RESUME, act, 0); return; }   /* a later resume */
    /* Android's NativeActivity takes the window's surface (getWindow().takeSurface), so its views and the theme's
     * windowBackground are never drawn. Husk's takeSurface is a no-op and the compositor draws the window's views over
     * the game's frames: an opaque theme background (black) hid everything. Clear it, so the views are transparent. */
    jvalue win = tl_jni_call(self, "getWindow", "()Landroid/view/Window;", NULL);
    if (tl_jni_pending()) tl_jni_clear();
    if (win.l) {
        jvalue nul[1]; memset(nul, 0, sizeof(nul));
        tl_jni_call(win.l, "setBackgroundDrawable", "(Landroid/graphics/drawable/Drawable;)V", nul);
        if (tl_jni_pending()) { tl_log_line("na32: clearing the window background threw"); tl_jni_clear(); }
        else tl_log_line("na32: window background cleared (the game draws the whole screen)");
    }
    static int queue_token;
    /* its window is the app's area, the size the display is reported as (husk-tl-dvm-android.c) */
    if (tl_javaapp_area_window) tl_javaapp_area_window(true);
    int ax, ay, aw, ah;
    if (tl_javaapp_window_area && tl_javaapp_window_area(&ax, &ay, &aw, &ah))
        tl_log_line("na32: the game's window is the app's area, %dx%d at %d,%d (the display it is told about)", aw, ah, ax, ay);
    uint32_t window = tl_a32_intern_host(tl_nwindow_get()), queue = tl_a32_intern_host(&queue_token);
    call_cb(cbs, CB_START, act, 0);
    call_cb(cbs, CB_RESUME, act, 0);
    call_cb(cbs, CB_WINDOW_CREATED, act, window);
    call_cb(cbs, CB_WINDOW_RESIZED, act, window);
    call_cb(cbs, CB_QUEUE_CREATED, act, queue);
    call_cb(cbs, CB_FOCUS, act, 1);
    tl_log_line("na32: lifecycle delivered after onResume (start, resume, window, input queue, focus)");
}

/* Diagnostics for Gamevil's NexusFont (Soccer Superstars): word-wrapped text comes out blank while single lines draw.
 * GFA_DrawText(x, y, ?, width) wraps g_strConv with Paint.breakText and a java.text.BreakIterator; log what it saw. */
static void after_nexus_drawtext(jobj *self, const jvalue *a)
{
    (void)self;
    static atomic_int n;
    if (atomic_fetch_add(&n, 1) >= 12) return;
    const char *C = "com/gamevil/nexus2/NexusFont";
    jvalue s = tl_jni_get_static(C, "g_strConv", "Ljava/lang/String;");
    jvalue p = tl_jni_get_static(C, "g_gfaPaint", "Landroid/graphics/Paint;");
    jvalue wb = tl_jni_get_static(C, "g_wordBreaker", "Ljava/text/BreakIterator;");
    if (tl_jni_pending()) tl_jni_clear();
    const char *t = s.l ? tl_jni_string(s.l) : NULL;
    int brk = -2;
    float meas = -1;
    if (s.l && p.l) {
        jvalue b[4]; memset(b, 0, sizeof(b));
        b[0].l = s.l; b[1].z = 1; b[2].f = a[3].f; b[3].l = NULL;
        brk = tl_jni_call(p.l, "breakText", "(Ljava/lang/String;ZF[F)I", b).i;
        jvalue m[1]; m[0].l = s.l;
        meas = tl_jni_call(p.l, "measureText", "(Ljava/lang/String;)F", m).f;
        if (tl_jni_pending()) { tl_log_line("nexusfont: breakText/measureText threw"); tl_jni_clear(); }
    }
    int first = -9, next = -9;
    if (wb.l && s.l) {
        jvalue st[1]; st[0].l = s.l;
        tl_jni_call(wb.l, "setText", "(Ljava/lang/String;)V", st);
        first = tl_jni_call(wb.l, "first", "()I", NULL).i;
        next = tl_jni_call(wb.l, "next", "()I", NULL).i;
        if (tl_jni_pending()) { tl_log_line("nexusfont: BreakIterator threw"); tl_jni_clear(); }
    }
    tl_log_line("nexusfont: DrawText(%.1f, %.1f, %d, width %.1f) text %s len %zu: breakText %d, measure %.1f, wordBreaker %s first %d next %d",
                a[0].f, a[1].f, a[2].i, a[3].f, t ? "set" : "NULL", t ? strlen(t) : 0, brk, meas,
                wb.l ? tl_jni_class_name(wb.l) : "NULL", first, next);
    if (t) tl_log_line("nexusfont:   \"%.80s\"", t);
}

/* Diagnostics for cocos2d-x labels (Soccer Superstars draws its text through Cocos2dxBitmap.createTextBitmap; the
 * word-wrapped ones, with a box size, come out blank): the label's text, font, size, alignment and box, and how
 * cocos2d's own computeTextProperty splits it (lines, widest line, total height). First 40 calls. */
static void after_cocos_text(jobj *self, const jvalue *a)
{
    (void)self;
    static atomic_int n;
    int k = atomic_fetch_add(&n, 1);
    if (k >= 40) return;
    const char *C = "org/cocos2dx/lib/Cocos2dxBitmap";
    const char *txt = a[0].l ? tl_jni_string(a[0].l) : NULL, *font = a[1].l ? tl_jni_string(a[1].l) : NULL;
    jobj *cls = tl_jni_class_object(C);
    int lines = -1, maxw = -1, toth = -1, hpl = -1;
    const char *l0 = NULL;
    if (cls && a[0].l && a[1].l) {
        jvalue np[3]; memset(np, 0, sizeof(np));
        np[0].l = a[1].l; np[1].i = a[2].i; np[2].i = a[3].i;
        jvalue paint = tl_jni_call(cls, "newPaint", "(Ljava/lang/String;II)Landroid/graphics/Paint;", np);
        if (tl_jni_pending()) { tl_log_line("cocostext: newPaint threw"); tl_jni_clear(); paint.l = NULL; }
        if (paint.l) {
            jvalue cp[4]; memset(cp, 0, sizeof(cp));
            cp[0].l = a[0].l; cp[1].l = paint.l; cp[2].i = a[4].i; cp[3].i = a[5].i;
            jvalue tp = tl_jni_call(cls, "computeTextProperty", "(Ljava/lang/String;Landroid/graphics/Paint;II)Lorg/cocos2dx/lib/Cocos2dxBitmap$TextProperty;", cp);
            if (tl_jni_pending()) { tl_log_line("cocostext: computeTextProperty threw"); tl_jni_clear(); tp.l = NULL; }
            if (tp.l) {
                maxw = tl_jni_get_field(tp.l, "maxWidth", "I").i;
                toth = tl_jni_get_field(tp.l, "totalHeight", "I").i;
                hpl = tl_jni_get_field(tp.l, "heightPerLine", "I").i;
                jvalue ls = tl_jni_get_field(tp.l, "lines", "[Ljava/lang/String;");
                jobj *arr = (jobj *)ls.l;
                if (arr) { lines = (int)arr->oarr.len; if (lines > 0 && arr->oarr.v[0]) l0 = tl_jni_string(arr->oarr.v[0]); }
            }
        }
    }
    tl_log_line("cocostext #%d: font %s size %d align %#x box %dx%d (arg7 %d): %d lines, widest %d, height %d (%d per line); text \"%.60s\" first line \"%.40s\"",
                k, font ? font : "NULL", a[2].i, a[3].i, a[4].i, a[5].i, a[6].i, lines, maxw, toth, hpl, txt ? txt : "(null)", l0 ? l0 : "");
}

/* 16-bit bitmaps and ShortBuffers. Husk's Bitmap.copyPixelsToBuffer/FromBuffer (in the framework borrowed from Husk
 * 3.4, so fixed here) have no RGB_565-with-a-ShortBuffer case: to a ShortBuffer they convert the pixels and write
 * nothing, from one they return without reading. Gamevil's NexusFont runs in that mode in a 16-bit game (Soccer
 * Superstars: r5 g6 b5) -- it draws each glyph into an RGB_565 bitmap and reads it back through a ShortBuffer -- so
 * all of its system-font text came out blank. After the framework's method returns, the missing case is done here. */
static int bitmap_config(jobj *bm)   /* the Config's ordinal: 0 ALPHA_8, 1 RGB_565, 2 ARGB_4444, 3 ARGB_8888; -1 unknown */
{
    jvalue cfg = tl_jni_get_field(bm, "mConfig", "Landroid/graphics/Bitmap$Config;");
    if (!cfg.l) return -1;
    jvalue o = tl_jni_call((jobj *)cfg.l, "ordinal", "()I", NULL);
    if (tl_jni_pending()) { tl_jni_clear(); return -1; }
    return o.i;
}
static int bitmap_is_565(jobj *bm) { return bitmap_config(bm) == 1; }
static jobj *bitmap_pixels(jobj *bm, int32_t w, int32_t h, bool write, jobj *px);
/* NexusFont: GFA_Init(w, h, bpp, colorkey, antialias, locale) once, and how often the drawing calls come */
static void after_nexus_init(jobj *self, const jvalue *a)
{
    (void)self;
    tl_log_line("nexusfont: GFA_Init %dx%d, %d bpp, colorkey %#x", a[0].i, a[1].i, a[2].i, a[3].i);
}
static void after_nexus_call(jobj *self, const jvalue *a)
{
    (void)self; (void)a;
    static atomic_int n;
    int k = atomic_fetch_add(&n, 1);
    if (k == 0 || k == 100 || k == 10000) tl_log_line("nexusfont: %d drawing calls so far", k + 1);
}
/* the heap int[] behind an IntBuffer (IntBuffer.wrap), at its position; NULL for a direct one */
static uint32_t *int_buffer_at(jobj *buf, int32_t *room)
{
    const char *cn = buf ? tl_jni_class_name(buf) : "?";
    if (!strstr(cn, "IntBuffer")) return NULL;
    jvalue hb = tl_jni_get_field(buf, "hb", "[I");
    jobj *arr = (jobj *)hb.l;
    if (!arr || arr->kind != TL_K_PRIM_ARRAY) return NULL;
    int32_t off = tl_jni_get_field(buf, "offset", "I").i, pos = tl_jni_get_field(buf, "position", "I").i;
    int32_t lim = tl_jni_get_field(buf, "limit", "I").i;
    if (off < 0 || pos < 0 || (uint32_t)(off + pos) > arr->arr.len) return NULL;
    *room = (lim > pos ? lim : (int32_t)arr->arr.len - off) - pos;
    if ((uint32_t)(off + pos + *room) > arr->arr.len) *room = (int32_t)arr->arr.len - off - pos;
    return (uint32_t *)arr->arr.data + off + pos;
}
/* say once why a copy was left to the framework: which config and buffer class it saw */
static void copy_note(const char *what, jobj *bm, jobj *buf)
{
    static atomic_int said;
    if (atomic_fetch_add(&said, 1) >= 6) return;
    tl_log_line("javaapp: Bitmap.%s: config %d, buffer %s; not handled here", what, bm ? bitmap_config(bm) : -1, buf ? tl_jni_class_name(buf) : "null");
}
/* ARGB_8888 into/from an IntBuffer. Android copies the bitmap's memory as it is: premultiplied R,G,B,A bytes, so each
 * int (little-endian) reads 0xAABBGGRR. Husk's framework writes nothing to an IntBuffer and reads nothing from one;
 * Gamevil's NexusFont in a 32-bit game draws its text into an ARGB_8888 bitmap and reads it back that way. */
static bool copy_8888(jobj *bm, jobj *buf, bool to)
{
    if (bitmap_config(bm) != 3) return false;
    int32_t room = 0;
    uint32_t *p = int_buffer_at(buf, &room);
    if (!p) return false;
    int32_t w = tl_jni_get_field(bm, "mWidth", "I").i, h = tl_jni_get_field(bm, "mHeight", "I").i;
    if (w <= 0 || h <= 0) return false;
    int32_t n = w * h < room ? w * h : room;
    jobj *px;
    if (to) {
        if (!(px = bitmap_pixels(bm, w, h, false, NULL))) return false;
        const uint32_t *s = (const uint32_t *)px->arr.data;
        for (int32_t i = 0; i < n; i++) {
            uint32_t c = s[i], a = c >> 24, r = (c >> 16) & 255, g = (c >> 8) & 255, b = c & 255;
            if (a != 255) { r = r * a / 255; g = g * a / 255; b = b * a / 255; }
            p[i] = a << 24 | b << 16 | g << 8 | r;
        }
    } else {
        if (!(px = tl_jni_new_prim_array('I', (uint32_t)(w * h)))) return false;
        uint32_t *d = (uint32_t *)px->arr.data;
        for (int32_t i = 0; i < n; i++) {
            uint32_t c = p[i], a = c >> 24, r = c & 255, g = (c >> 8) & 255, b = (c >> 16) & 255;
            if (a && a != 255) { r = r * 255 / a; g = g * 255 / a; b = b * 255 / a; if (r > 255) r = 255; if (g > 255) g = 255; if (b > 255) b = 255; }
            d[i] = a << 24 | r << 16 | g << 8 | b;
        }
        bitmap_pixels(bm, w, h, true, px);
    }
    int32_t pos = tl_jni_get_field(buf, "position", "I").i;
    jvalue np; np.j = 0; np.i = pos + n;
    tl_jni_set_field(buf, "position", "I", np);
    static atomic_int said;
    if (!atomic_exchange(&said, 1)) tl_log_line("javaapp: a 32-bit bitmap copied %s an IntBuffer (%dx%d): done by Husk's own copy", to ? "to" : "from", w, h);
    return true;
}
/* the heap array behind a ShortBuffer, and where in it the buffer's position is; NULL for a direct one */
static int16_t *short_buffer_at(jobj *buf, int32_t *room)
{
    const char *cn = buf ? tl_jni_class_name(buf) : "?";
    if (!strstr(cn, "ShortBuffer")) return NULL;
    jvalue hb = tl_jni_get_field(buf, "hb", "[S");
    jobj *arr = (jobj *)hb.l;
    if (!arr || arr->kind != TL_K_PRIM_ARRAY) return NULL;
    int32_t off = tl_jni_get_field(buf, "offset", "I").i, pos = tl_jni_get_field(buf, "position", "I").i;
    int32_t lim = tl_jni_get_field(buf, "limit", "I").i;
    if (off < 0 || pos < 0 || (uint32_t)(off + pos) > arr->arr.len) return NULL;
    *room = (lim > pos ? lim : (int32_t)arr->arr.len - off) - pos;
    if ((uint32_t)(off + pos + *room) > arr->arr.len) *room = (int32_t)arr->arr.len - off - pos;
    return (int16_t *)arr->arr.data + off + pos;
}
static jobj *bitmap_pixels(jobj *bm, int32_t w, int32_t h, bool write, jobj *px)
{
    if (!px) px = tl_jni_new_prim_array('I', (uint32_t)(w * h));
    if (!px) return NULL;
    jvalue p[7]; memset(p, 0, sizeof(p));
    p[0].l = px; p[1].i = 0; p[2].i = w; p[3].i = 0; p[4].i = 0; p[5].i = w; p[6].i = h;
    tl_jni_call(bm, write ? "setPixels" : "getPixels", "([IIIIIII)V", p);
    if (tl_jni_pending()) { tl_jni_clear(); return NULL; }
    return px;
}
static void after_copy_to_buffer(jobj *self, const jvalue *a)
{
    if (!self || !a[0].l) return;
    if (copy_8888(self, (jobj *)a[0].l, true)) return;
    if (!bitmap_is_565(self)) { copy_note("copyPixelsToBuffer", self, (jobj *)a[0].l); return; }
    int32_t room = 0;
    int16_t *dst = short_buffer_at((jobj *)a[0].l, &room);
    if (!dst) { copy_note("copyPixelsToBuffer", self, (jobj *)a[0].l); return; }
    int32_t w = tl_jni_get_field(self, "mWidth", "I").i, h = tl_jni_get_field(self, "mHeight", "I").i;
    if (w <= 0 || h <= 0) return;
    jobj *px = bitmap_pixels(self, w, h, false, NULL);
    if (!px) return;
    const uint32_t *s = (const uint32_t *)px->arr.data;
    int32_t n = w * h < room ? w * h : room;
    for (int32_t i = 0; i < n; i++) {
        uint32_t c = s[i];
        dst[i] = (int16_t)(((c >> 8) & 0xf800) | ((c >> 5) & 0x07e0) | ((c >> 3) & 0x001f));
    }
    int32_t pos = tl_jni_get_field((jobj *)a[0].l, "position", "I").i;
    jvalue np; np.j = 0; np.i = pos + n;
    tl_jni_set_field((jobj *)a[0].l, "position", "I", np);
    static atomic_int said;
    if (!atomic_exchange(&said, 1)) tl_log_line("javaapp: a 16-bit bitmap copied to a ShortBuffer (%dx%d): done by Husk's own copy", w, h);
}
static void after_copy_from_buffer(jobj *self, const jvalue *a)
{
    if (!self || !a[0].l) return;
    if (copy_8888(self, (jobj *)a[0].l, false)) return;
    if (!bitmap_is_565(self)) return;
    int32_t room = 0;
    int16_t *src = short_buffer_at((jobj *)a[0].l, &room);
    if (!src) return;
    int32_t w = tl_jni_get_field(self, "mWidth", "I").i, h = tl_jni_get_field(self, "mHeight", "I").i;
    if (w <= 0 || h <= 0) return;
    jobj *px = tl_jni_new_prim_array('I', (uint32_t)(w * h));
    if (!px) return;
    uint32_t *d = (uint32_t *)px->arr.data;
    int32_t n = w * h < room ? w * h : room;
    for (int32_t i = 0; i < n; i++) {
        uint32_t v = (uint16_t)src[i], r = (v >> 11) & 31, g = (v >> 5) & 63, b = v & 31;
        d[i] = 0xff000000u | (r * 255 / 31) << 16 | (g * 255 / 63) << 8 | (b * 255 / 31);
    }
    bitmap_pixels(self, w, h, true, px);
    int32_t pos = tl_jni_get_field((jobj *)a[0].l, "position", "I").i;
    jvalue np; np.j = 0; np.i = pos + n;
    tl_jni_set_field((jobj *)a[0].l, "position", "I", np);
}

/*
 * View's state sets. Husk 3.4's framework (the borrowed dex: Java edits do not apply) gives View the eight state sets it uses
 * itself and leaves Android's other combinations (ENABLED_SELECTED_STATE_SET, PRESSED_ENABLED_FOCUSED_STATE_SET and the rest)
 * null. Gamevil's news banner (Cartoon Wars Blade) builds a StateListDrawable with ENABLED_SELECTED_STATE_SET; the null spec
 * crashed StateSet.stateSetMatches ("Attempt to get length of null array") before the game started. After View's <clinit>,
 * every combination still null gets its states. Android names them PRESSED, ENABLED, FOCUSED, SELECTED, WINDOW_FOCUSED, in
 * that order; the attribute ids come from the framework's own single sets.
 */
static void after_view_clinit(jobj *self, const jvalue *a)
{
    (void)self; (void)a;
    static const char *part[5] = { "PRESSED", "ENABLED", "FOCUSED", "SELECTED", "WINDOW_FOCUSED" };
    int32_t attr[5] = { 0x010100a7, 0x0101009e, 0x0101009c, 0x010100a1, 0x0101009d };   /* android.R.attr.state_* */
    for (int i = 0; i < 5; i++) {
        char one[48]; snprintf(one, sizeof(one), "%s_STATE_SET", part[i]);
        jvalue v = tl_jni_get_static("android/view/View", one, "[I");
        if (tl_jni_pending()) { tl_jni_clear(); continue; }
        jobj *arr = (jobj *)v.l;
        if (arr && arr->arr.len >= 1 && arr->arr.data && ((int32_t *)arr->arr.data)[0]) attr[i] = ((int32_t *)arr->arr.data)[0];
    }
    int filled = 0;
    for (int mask = 3; mask < 32; mask++) {
        if (!(mask & (mask - 1))) continue;          /* the single sets are the framework's own */
        char name[96] = ""; int32_t ids[5]; uint32_t n = 0;
        for (int i = 0; i < 5; i++) if (mask & (1 << i)) {
            if (n) strcat(name, "_");
            strcat(name, part[i]);
            ids[n++] = attr[i];
        }
        strcat(name, "_STATE_SET");
        jvalue cur = tl_jni_get_static("android/view/View", name, "[I");
        if (tl_jni_pending()) { tl_jni_clear(); continue; }
        if (cur.l) continue;
        jobj *arr = tl_jni_new_prim_array('I', n);
        if (!arr || !arr->arr.data) continue;
        memcpy(arr->arr.data, ids, n * sizeof(int32_t));
        jvalue v; memset(&v, 0, sizeof(v)); v.l = arr;
        tl_jni_set_static("android/view/View", name, "[I", v);
        filled++;
    }
    if (filled) tl_log_line("javaapp: %d of View's state sets were null in the framework: filled in", filled);
}

/* After EGL10's <clinit>: the 3.4 framework leaves EGL_NO_CONTEXT, EGL_NO_DISPLAY and EGL_NO_SURFACE null. On Android they are
 * objects (EGLContextImpl(0) and the like; only EGL_DEFAULT_DISPLAY is null), and games compare with them through equals():
 * Batman: Arkham City Lockdown's vResume calls eglGetCurrentContext().equals(EGL10.EGL_NO_CONTEXT), and HuskEGL answers with that
 * same constant when no context is current, so the call itself threw NullPointerException. Here each is an object of the
 * abstract class itself. HuskEGL tells its own contexts and surfaces by instanceof HuskEGL$Context / $Surface, and the framework's
 * EGL14 and GLSurfaceView compare with these constants by identity and test null on its own, so they still mean "none". */
static void after_egl10_clinit(jobj *self, const jvalue *args)
{
    (void)self; (void)args;
    static const char *const EGL10 = "javax/microedition/khronos/egl/EGL10";
    static const char *const k[3][2] = {
        { "EGL_NO_CONTEXT", "javax/microedition/khronos/egl/EGLContext" },
        { "EGL_NO_DISPLAY", "javax/microedition/khronos/egl/EGLDisplay" },
        { "EGL_NO_SURFACE", "javax/microedition/khronos/egl/EGLSurface" },
    };
    int made = 0;
    for (int i = 0; i < 3; i++) {
        char sig[96];
        snprintf(sig, sizeof(sig), "L%s;", k[i][1]);
        jvalue cur = tl_jni_get_static(EGL10, k[i][0], sig);
        if (tl_jni_pending()) { tl_jni_clear(); continue; }
        if (cur.l) continue;
        jobj *o = tl_jni_new_object(tl_jni_class(k[i][1]));
        if (!o) continue;
        jvalue v; memset(&v, 0, sizeof(v)); v.l = o;
        tl_jni_set_static(EGL10, k[i][0], sig, v);
        if (tl_jni_pending()) { tl_jni_clear(); continue; }
        made++;
    }
    if (made) tl_log_line("javaapp: %d of EGL10's EGL_NO_* constants were null in the framework: made objects, as on Android", made);
}

/* After MediaPlayer.prepare(): the 3.4 framework's synchronous prepare opens the decoder and returns, and only prepareAsync
 * tells the OnPreparedListener. Android tells it after either. Batman: Arkham City Lockdown prepares each movie with prepare()
 * on a thread of its own and starts it from onPrepared (MoviePreparationThread), so a movie whose sound Husk can decode would
 * never start, never end, and the engine would wait for it. The listener is told from the main loop by the framework's own
 * runnable for that (MediaPlayer$$ExternalSyntheticLambda5, which calls lambda$prepareAsync$0: mOnPrepared.onPrepared), or
 * directly if that class is not there. A post hook runs only when prepare() returned normally. */
static void after_mediaplayer_prepare(jobj *self, const jvalue *args)
{
    (void)args;
    if (!self) return;
    jvalue l = tl_jni_get_field(self, "mOnPrepared", "Landroid/media/MediaPlayer$OnPreparedListener;");
    if (tl_jni_pending()) { tl_jni_clear(); return; }
    if (!l.l) return;
    jvalue h = tl_jni_get_field(self, "mMain", "Landroid/os/Handler;");
    if (tl_jni_pending()) { tl_jni_clear(); h.l = NULL; }
    tl_jclass *jc = dvm_class_named("android/media/MediaPlayer$$ExternalSyntheticLambda5");
    dvm_class *c = jc ? dvm_class_of(jc) : NULL;
    dvm_method *init = c ? dvm_find_method(c, "<init>", "(Landroid/media/MediaPlayer;)V", false) : NULL;
    dvm_method *lam = dvm_find_method(dvm_class_of(dvm_object_class(self)), "lambda$prepareAsync$0$android-media-MediaPlayer", "()V", false);
    if (h.l && init && lam && dvm_ensure_init(c)) {
        jobj *r = dvm_new_object(jc); dvm_slots(r);
        jvalue p, rv; p.j = 0; p.l = self;
        if (dvm_call(init, r, &p, &rv)) {
            jvalue pa; pa.j = 0; pa.l = r;
            tl_jni_call((jobj *)h.l, "post", "(Ljava/lang/Runnable;)Z", &pa);
            if (!tl_jni_pending()) return;
        }
    }
    if (tl_jni_pending()) tl_jni_clear();
    jvalue arg; arg.j = 0; arg.l = self;
    tl_jni_call((jobj *)l.l, "onPrepared", "(Landroid/media/MediaPlayer;)V", &arg);
    if (tl_jni_pending()) tl_jni_clear();
}

/* After MediaPlayer.setDataSource(descriptor ...): Android's player keeps a copy of the descriptor, so the usual
 *     player.setDataSource(afd.getFileDescriptor(), afd.getStartOffset(), afd.getLength()); afd.close(); player.prepare();
 * works there. The 3.4 framework keeps the descriptor's number (mFd) and reads the file in prepare(), by which time the
 * number is closed or names another file: Batman: Arkham City Lockdown's music and every sound it plays through a
 * MediaPlayer failed with "AudioToolbox cannot read this file" (the bytes were not its Ogg file's). The player gets a
 * copy of its own here, closed when it is reset or released (release() calls reset()), or given another source. */
#define NMPFD 64
static struct { jobj *player; int fd; } g_mpfd[NMPFD];
static unsigned g_mpfd_next;
static pthread_mutex_t g_mpfd_lk = PTHREAD_MUTEX_INITIALIZER;
static void mpfd_drop(jobj *player)      /* g_mpfd_lk held */
{
    for (int i = 0; i < NMPFD; i++)
        if (g_mpfd[i].player == player) { close(g_mpfd[i].fd); g_mpfd[i].player = NULL; }
}
static void after_mediaplayer_source(jobj *self, const jvalue *args)
{
    (void)args;
    if (!self) return;
    jvalue v = tl_jni_get_field(self, "mFd", "I");
    if (tl_jni_pending()) { tl_jni_clear(); return; }
    pthread_mutex_lock(&g_mpfd_lk);
    bool ours = false;
    for (int i = 0; i < NMPFD; i++) if (g_mpfd[i].player == self && g_mpfd[i].fd == v.i) ours = true;   /* the nested call's */
    int d = ours || v.i < 0 ? -1 : dup(v.i);
    if (d >= 0) {
        mpfd_drop(self);
        int at = -1;
        for (int i = 0; i < NMPFD && at < 0; i++) if (!g_mpfd[i].player) at = i;
        if (at < 0) { at = (int)(g_mpfd_next++ % NMPFD); close(g_mpfd[at].fd); }     /* 64 players with a source at once */
        g_mpfd[at].player = self; g_mpfd[at].fd = d;
    }
    pthread_mutex_unlock(&g_mpfd_lk);
    if (d < 0) return;
    jvalue nv; nv.j = 0; nv.i = d;
    tl_jni_set_field(self, "mFd", "I", nv);
    if (tl_jni_pending()) tl_jni_clear();
    static atomic_int said;
    if (atomic_fetch_add(&said, 1) == 0) tl_log_line("javaapp: MediaPlayer keeps its own copy of a descriptor it is given, as on Android");
}
static void after_mediaplayer_reset(jobj *self, const jvalue *args)
{
    (void)args;
    if (!self) return;
    pthread_mutex_lock(&g_mpfd_lk);
    mpfd_drop(self);
    pthread_mutex_unlock(&g_mpfd_lk);
}

/* Run after a Java method returns (husk-tl-dvm.c): Activity.onCreate(Bundle), for the above; NexusFont diagnostics. */
dvm_post_fn dvm_post_hook(const char *cls, const char *name, const char *sig)
{
    if (!strcmp(cls, "android/view/View") && !strcmp(name, "<clinit>") && !strcmp(sig, "()V")) return after_view_clinit;
    if (!strcmp(cls, "javax/microedition/khronos/egl/EGL10") && !strcmp(name, "<clinit>") && !strcmp(sig, "()V")) return after_egl10_clinit;
    if (!strcmp(cls, "android/media/MediaPlayer") && !strcmp(name, "prepare") && !strcmp(sig, "()V")) return after_mediaplayer_prepare;
    if (!strcmp(cls, "android/media/MediaPlayer") && !strcmp(name, "setDataSource")
        && (!strcmp(sig, "(Ljava/io/FileDescriptor;JJ)V") || !strcmp(sig, "(Landroid/content/res/AssetFileDescriptor;)V"))) return after_mediaplayer_source;
    if (!strcmp(cls, "android/media/MediaPlayer") && !strcmp(name, "reset") && !strcmp(sig, "()V")) return after_mediaplayer_reset;
    if (!strcmp(cls, "android/app/Activity") && !strcmp(name, "onCreate") && !strcmp(sig, "(Landroid/os/Bundle;)V")) return after_activity_create;
    if (!strcmp(cls, "android/app/Activity") && !strcmp(name, "huskResume") && !strcmp(sig, "()V")) return after_activity_resume;
    if (!strcmp(cls, "com/gamevil/nexus2/NexusFont") && !strcmp(name, "GFA_DrawText") && !strcmp(sig, "(FFIF)[F")) return after_nexus_drawtext;
    if (!strcmp(cls, "com/gamevil/nexus2/NexusFont") && !strcmp(name, "GFA_Init") && !strcmp(sig, "(IIIIZI)Z")) return after_nexus_init;
    if (!strcmp(cls, "com/gamevil/nexus2/NexusFont") && (!strcmp(name, "GFA_DrawFont") || !strcmp(name, "GFA_GetPixels32") || !strcmp(name, "GFA_GetPixels16")))
        return after_nexus_call;
    if (!strcmp(cls, "android/graphics/Bitmap") && !strcmp(sig, "(Ljava/nio/Buffer;)V")) {
        if (!strcmp(name, "copyPixelsToBuffer")) return after_copy_to_buffer;
        if (!strcmp(name, "copyPixelsFromBuffer")) return after_copy_from_buffer;
    }
    if (!strcmp(cls, "org/cocos2dx/lib/Cocos2dxBitmap") && !strcmp(name, "createTextBitmap") && !strcmp(sig, "(Ljava/lang/String;Ljava/lang/String;IIIII)V"))
        return after_cocos_text;
    return NULL;
}
