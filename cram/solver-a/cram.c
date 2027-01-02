/* Misère (and normal) Cram solver. Single thread, exact transposition keys.
 *
 * Position = free cells (bitboard, 8 columns per row, up to 8x8)
 *          + nim heap *n + p copies of *1 (p in {0,1}).
 * win(pos) = 1 if the player to move wins.
 *
 * Reductions used (all exact, valid in normal AND misère play):
 *  - cells with no free neighbour are deleted (no move can use them);
 *  - a connected region of 2 or 3 cells has game tree exactly *1 (every move
 *    leaves only dead cells); it is deleted and p is toggled, because
 *    * + * = 0 in misère play as well as in normal play (proof in NOTES.md);
 *  - *1 + *1 = 0 and *1 alone = heap 1, so p survives only next to n >= 2;
 *  - the whole remaining board is put in canonical form: each of the 8
 *    symmetries of the 8x8 frame, shifted to the top-left corner, minimum.
 *    (Same game tree, so exact.)
 * NO nimber/XOR splitting is used in misère mode.
 *
 * Usage:
 *   cram W H [flags]          solve W x H board, print value
 *   flags: -normal  normal play;  -n K  only test heap K (outcome of board+*K)
 *          -tt LOG2  table size;  -ck FILE  checkpoint log;  -ckd D  depth
 *          -secs S  stop after S seconds;  -stop FILE  stop when FILE exists
 *          -test N  random oracle tests;  -xortest N  broken XOR-split test
 *          -noorder  plain move order
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

typedef uint64_t u64;
#ifndef S
#define S 8   /* row stride: 8 (boards up to 8x8, all 8 symmetries) or 16 (up to 4 rows x 16 columns, 4 symmetries) */
#endif
#if S == 8
#define COL0 0x0101010101010101ULL
#define COL7 0x8080808080808080ULL
#else
#define COL0 0x0001000100010001ULL
#define COL7 0x8000800080008000ULL
#endif

static int NORMAL = 0, ORDER = 1;
static u64 nodes = 0;
static time_t t_start; static long max_secs = 0; static const char *stopfile = 0;
static FILE *ckf = 0; static int ckd = 3;

/* ---------- bit tricks ---------- */
#if S == 8
static inline u64 flipV(u64 x) { return __builtin_bswap64(x); }
#else
static inline u64 flipV(u64 x) { x = ((x >> 16) & 0x0000FFFF0000FFFFULL) | ((x & 0x0000FFFF0000FFFFULL) << 16); return (x >> 32) | (x << 32); }
#endif
static inline u64 flipH(u64 x) {
    x = ((x >> 1) & 0x5555555555555555ULL) | ((x & 0x5555555555555555ULL) << 1);
    x = ((x >> 2) & 0x3333333333333333ULL) | ((x & 0x3333333333333333ULL) << 2);
    x = ((x >> 4) & 0x0F0F0F0F0F0F0F0FULL) | ((x & 0x0F0F0F0F0F0F0F0FULL) << 4);
#if S == 16
    x = ((x >> 8) & 0x00FF00FF00FF00FFULL) | ((x & 0x00FF00FF00FF00FFULL) << 8);
#endif
    return x;
}
static inline u64 transp(u64 x) { /* main-diagonal transpose of 8x8 */
    u64 t;
    t = (x ^ (x >> 7)) & 0x00AA00AA00AA00AAULL; x ^= t ^ (t << 7);
    t = (x ^ (x >> 14)) & 0x0000CCCC0000CCCCULL; x ^= t ^ (t << 14);
    t = (x ^ (x >> 28)) & 0x00000000F0F0F0F0ULL; x ^= t ^ (t << 28);
    return x;
}
static inline u64 topleft(u64 x) {
    if (!x) return 0;
    x >>= S * (__builtin_ctzll(x) / S);
    u64 o = x; o |= o >> 32; o |= o >> 16;
#if S == 8
    o |= o >> 8; o &= 0xFF;
#else
    o &= 0xFFFF;
#endif
    return x >> __builtin_ctzll(o);
}
static inline u64 nbrs(u64 m) {
    return ((m << 1) & ~COL0) | ((m >> 1) & ~COL7) | (m << S) | (m >> S);
}
static u64 canon(u64 m) {
    u64 best = ~0ULL, a = m, c;
    for (int t = 0; t < (S == 8 ? 2 : 1); t++) {
        c = topleft(a); if (c < best) best = c;
        c = topleft(flipH(a)); if (c < best) best = c;
        c = topleft(flipV(a)); if (c < best) best = c;
        c = topleft(flipV(flipH(a))); if (c < best) best = c;
        a = transp(m);
    }
    return best;
}
static inline u64 fill(u64 seed, u64 m) {
    u64 c = seed, n;
    while ((n = (c | nbrs(c)) & m) != c) c = n;
    return c;
}
/* delete dead cells and 2/3-cell regions (toggling p); returns new board */
static u64 reduce(u64 m, int *p) {
    m &= nbrs(m);
    u64 rem = m;
    while (rem) {
        u64 comp = fill(rem & -rem, m);
        rem &= ~comp;
        int k = __builtin_popcountll(comp);
        if (k <= 3) { m &= ~comp; if (k >= 2) *p ^= 1; }
    }
    return m;
}
static inline void fixnp(int *n, int *p) {
    if (*p && *n <= 1) { *n ^= 1; *p = 0; } /* *1+*1=0, *1 alone = heap 1 */
}
static int nimwin(int n, int p) { /* heaps {n} plus *1 if p */
    if (NORMAL) return (n ^ p) != 0;
    if (n <= 1) return ((n + p) % 2) == 0;
    return (n ^ p) != 0;
}
static inline u64 hmoves(u64 m) { return m & (m >> 1) & ~COL7; }
static inline u64 vmoves(u64 m) { return m & (m >> S); }

/* ---------- transposition table ---------- */
typedef struct { u64 k; uint8_t np; uint8_t info; } Ent; /* info: 1=used 2=win 4=pinned, work<<3 */
static Ent *tt; static u64 ttmask;
static inline u64 hsh(u64 k, int np) {
    u64 h = k * 0x9E3779B97F4A7C15ULL ^ (u64)np * 0xC2B2AE3D27D4EB4FULL;
    h ^= h >> 29; h *= 0xBF58476D1CE4E5B9ULL; h ^= h >> 32; return h;
}
static int tt_get(u64 k, int np) {
    u64 b = (hsh(k, np) & ttmask) & ~3ULL;
    for (int i = 0; i < 4; i++) {
        Ent *e = &tt[b + i];
        if ((e->info & 1) && e->k == k && e->np == np) return (e->info >> 1) & 1;
    }
    return -1;
}
static void tt_put(u64 k, int np, int win, int work, int pin) {
    u64 b = (hsh(k, np) & ttmask) & ~3ULL;
    int vi = -1, vw = 999;
    for (int i = 0; i < 4; i++) {
        Ent *e = &tt[b + i];
        if (!(e->info & 1)) { vi = i; break; }
        if (e->info & 4) continue;
        if ((e->info >> 3) < vw) { vw = e->info >> 3; vi = i; }
    }
    if (vi < 0) return;
    if (work > 31) work = 31;
    Ent *e = &tt[b + vi];
    e->k = k; e->np = (uint8_t)np; e->info = (uint8_t)(1 | (win << 1) | (pin << 2) | (work << 3));
}
static u64 stored = 0;

static void check_stop(void) {
    if (max_secs && time(0) - t_start >= max_secs) { fprintf(stderr, "time limit, stopping\n"); if (ckf) fflush(ckf); exit(3); }
    if (stopfile && access(stopfile, F_OK) == 0) { fprintf(stderr, "stop file, stopping\n"); if (ckf) fflush(ckf); exit(3); }
}

/* ---------- search ---------- */
typedef struct { u64 m; int n, p, score; } Child;

/* m must be reduced and (n,p) fixed; m != 0 */
static int solve(u64 m, int n, int p, int depth) {
    u64 k = canon(m); int np = n | (p << 6);
    int r = tt_get(k, np);
    if (r >= 0) return r;
    if ((++nodes & 0xFFFFF) == 0) check_stop();
    u64 n0 = nodes;
    Child ch[160]; int nc = 0;
    int win = 0;
    u64 h = hmoves(m), v = vmoves(m);
    /* board moves */
    for (int dir = 0; dir < 2 && !win; dir++) {
        u64 mv = dir ? v : h; int sh = dir ? S : 1;
        while (mv) {
            u64 b = mv & -mv; mv &= mv - 1;
            int cp = p, cn = n;
            u64 cm = reduce(m ^ (b | (b << sh)), &cp);
            fixnp(&cn, &cp);
            int cr;
            if (!cm) cr = nimwin(cn, cp);
            else cr = tt_get(canon(cm), cn | (cp << 6));
            if (cr == 0) { win = 1; break; }
            if (cr < 0) { ch[nc].m = cm; ch[nc].n = cn; ch[nc].p = cp;
                ch[nc].score = ORDER ? __builtin_popcountll(hmoves(cm) | vmoves(cm)) : 0; nc++; }
        }
    }
    /* heap moves */
    if (!win) {
        int opts[70], no = 0;
        for (int j = 0; j < n; j++) opts[no++] = j;           /* n -> j */
        if (p) opts[no++] = -1;                               /* remove *1 */
        for (int i = 0; i < no && !win; i++) {
            int cn = n, cp = p;
            if (opts[i] < 0) cp = 0; else cn = opts[i];
            fixnp(&cn, &cp);
            int cr = tt_get(k, cn | (cp << 6));
            if (cr == 0) { win = 1; break; }
            if (cr < 0) { ch[nc].m = m; ch[nc].n = cn; ch[nc].p = cp; ch[nc].score = 1000; nc++; }
        }
    }
    if (!win && nc == 0 && h == 0 && v == 0 && n == 0 && p == 0) win = !NORMAL; /* unreachable: m!=0 reduced has moves */
    if (!win) {
        if (ORDER) { /* insertion sort by score: fewest opponent moves first */
            for (int i = 1; i < nc; i++) { Child t = ch[i]; int j = i - 1;
                while (j >= 0 && ch[j].score > t.score) { ch[j + 1] = ch[j]; j--; } ch[j + 1] = t; }
        }
        for (int i = 0; i < nc; i++) {
            if (solve(ch[i].m, ch[i].n, ch[i].p, depth + 1) == 0) { win = 1; break; }
        }
    }
    u64 w = nodes - n0 + 1; int lw = 63 - __builtin_clzll(w);
    int pin = 0;
    if (ckf && depth <= ckd) { fprintf(ckf, "%llx %d %d\n", (unsigned long long)k, np, win); fflush(ckf); pin = 1; }
    tt_put(k, np, win, lw, pin); stored++;
    return win;
}
/* outcome of arbitrary board + *n */
static int win_of(u64 m, int n) {
    int p = 0; m = reduce(m, &p); fixnp(&n, &p);
    if (!m) return nimwin(n, p);
    return solve(m, n, p, 0);
}
static int gvalue(u64 m) { for (int n = 0; ; n++) if (!win_of(m, n)) return n; }

/* ---------- naive oracle: raw recursion, own memo, no reductions ---------- */
#define NB (1 << 22)
static u64 *nk; static int8_t *nv; static long nused = 0;
static int naive(u64 m, int n) {
    u64 key = m ^ ((u64)n << 58) ^ 0x1234567ULL; /* boards <= 4x5 use low 36 bits */
    u64 i = (key * 0x9E3779B97F4A7C15ULL) >> 42;
    while (nv[i] >= 0) { if (nk[i] == key) return nv[i]; i = (i + 1) & (NB - 1); }
    int any = 0, win = 0;
    u64 h = hmoves(m), v = vmoves(m);
    for (u64 mv = h; mv && !win; mv &= mv - 1) { u64 b = mv & -mv; any = 1; if (!naive(m ^ (b | b << 1), n)) win = 1; }
    for (u64 mv = v; mv && !win; mv &= mv - 1) { u64 b = mv & -mv; any = 1; if (!naive(m ^ (b | b << S), n)) win = 1; }
    for (int j = 0; j < n && !win; j++) { any = 1; if (!naive(m, j)) win = 1; }
    if (!any) win = !NORMAL;
    u64 j = (key * 0x9E3779B97F4A7C15ULL) >> 42;
    while (nv[j] >= 0) j = (j + 1) & (NB - 1);
    nk[j] = key; nv[j] = (int8_t)win; nused++;
    return win;
}

static u64 rect(int W, int H) { u64 m = 0; for (int r = 0; r < H; r++) for (int c = 0; c < W; c++) m |= 1ULL << (r * S + c); return m; }
static u64 rng = 88172645463325252ULL;
static u64 xr(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static int ncomp(u64 m) { int c = 0; u64 rem = m; while (rem) { rem &= ~fill(rem & -rem, m); c++; } return c; }

int main(int argc, char **argv) {
    int W = 0, H = 0, onlyn = -1, tlog = 24, ntest = 0, nxor = 0; const char *ckname = 0; u64 board = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "-normal")) NORMAL = 1;
        else if (!strcmp(argv[i], "-noorder")) ORDER = 0;
        else if (!strcmp(argv[i], "-n")) onlyn = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-tt")) tlog = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-ck")) ckname = argv[++i];
        else if (!strcmp(argv[i], "-ckd")) ckd = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-secs")) max_secs = atol(argv[++i]);
        else if (!strcmp(argv[i], "-stop")) stopfile = argv[++i];
        else if (!strcmp(argv[i], "-test")) ntest = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-board")) board = strtoull(argv[++i], 0, 16); /* solve this bitboard instead of W x H */
        else if (!strcmp(argv[i], "-xortest")) nxor = atoi(argv[++i]);
        else if (!W) W = atoi(argv[i]); else H = atoi(argv[i]);
    }
    if (!board && (W < 1 || H < 1 || W > S || H * S > 64)) { fprintf(stderr, "board %dx%d does not fit this build (S=%d): give columns then rows\n", W, H, S); return 2; }
    t_start = time(0);
    ttmask = (1ULL << tlog) - 1;
    tt = calloc(1ULL << tlog, sizeof(Ent));
    if (!tt) { fprintf(stderr, "no memory\n"); return 1; }
    if (ckname) { /* reload checkpoint, then append */
        FILE *f = fopen(ckname, "r"); unsigned long long k; int np, w; long cnt = 0;
        if (f) { while (fscanf(f, "%llx %d %d", &k, &np, &w) == 3) { tt_put(k, np, w, 31, 1); cnt++; } fclose(f); }
        fprintf(stderr, "checkpoint: loaded %ld entries\n", cnt);
        ckf = fopen(ckname, "a");
    }
    if (ntest) { /* compare against naive oracle on random partial boards (frame W x H) */
        nk = malloc(NB * 8); nv = malloc(NB); memset(nv, -1, NB);
        int bad = 0, multi = 0;
        u64 R = rect(W, H);
        for (int t = 0; t < ntest; t++) {
            u64 m = 0; int dens = 50 + (int)(xr() % 40);
            for (u64 x = R; x; x &= x - 1) if ((int)(xr() % 100) < dens) m |= x & -x;
            int n = (int)(xr() % 4);
            if (ncomp(m & nbrs(m)) >= 2) multi++;
            if (nused > NB / 4) { memset(nv, -1, NB); nused = 0; } /* shortcut: reset between boards only, so one board must fit in NB/4+its own states */
            int a = win_of(m, n), b = naive(m, n);
            if (a != b) { bad++; if (bad < 10) printf("MISMATCH m=%llx n=%d fast=%d naive=%d\n", (unsigned long long)m, n, a, b); }
        }
        printf("oracle test %s %dx%d: %d boards (%d multi-region), %d mismatches\n", NORMAL ? "normal" : "misere", W, H, ntest, multi, bad);
        return bad != 0;
    }
    if (nxor) { /* broken variant: decide sums by XOR of per-region values */
        int bad = 0, tried = 0; u64 R = rect(W, H);
        for (int t = 0; tried < nxor && t < 100 * nxor; t++) {
            u64 m = 0;
            for (u64 x = R; x; x &= x - 1) if (xr() % 100 < 70) m |= x & -x;
            int p0 = 0; u64 mr = reduce(m, &p0);
            if (p0 || ncomp(mr) < 2) continue;
            tried++;
            int g = 0; u64 rem = mr;
            while (rem) { u64 c = fill(rem & -rem, mr); rem &= ~c; g ^= gvalue(c); }
            int xorwin = g != 0, truewin = win_of(mr, 0);
            if (xorwin != truewin) bad++;
        }
        printf("XOR-split variant %s %dx%d: %d multi-region boards, %d disagree with full search\n", NORMAL ? "normal" : "misere", W, H, tried, bad);
        return 0;
    }
    u64 m = board ? board : rect(W, H);
    if (board) printf("board %llx\n", (unsigned long long)board);
    if (onlyn >= 0) {
        int r = win_of(m, onlyn);
        printf("%s %dx%d + *%d: %s  nodes=%llu stored=%llu secs=%ld\n", NORMAL ? "normal" : "misere", W, H, onlyn,
               r ? "N (mover wins)" : "P (mover loses)", (unsigned long long)nodes, (unsigned long long)stored, (long)(time(0) - t_start));
    } else {
        int g = gvalue(m);
        printf("%s %dx%d value %d  nodes=%llu stored=%llu secs=%ld\n", NORMAL ? "normal" : "misere", W, H, g,
               (unsigned long long)nodes, (unsigned long long)stored, (long)(time(0) - t_start));
    }
    if (ckf) fclose(ckf);
    return 0;
}
