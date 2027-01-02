/* mcram.c - independent misere Cram checker.
   Plain win/loss search of (board + nim heap *n) under the misere rule
   (player with no move WINS). Bitboard, transposition table, optional
   board symmetry and dead-cell removal (both proved in NOTES.md).
   Usage: mcram R C NMAX [log2_tt_entries] [nosym]
   Build: gcc -O2 -o mcram mcram.c      Planted fault: -DFAULT (normal-play terminal rule). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef uint64_t u64;
static int R, C, S;            /* rows, cols, stride = C+1 (padding column kills wraparound) */
static u64 FULL;               /* all board cells */
static int usesym = 1;
static u64 nodes = 0;
static u64 *tt; static u64 ttmask;   /* entry: bit63 valid, bit62 result(win), bits 56..61 heap, bits 0..55 board */
static unsigned short revt[1 << 16];

static u64 hflip(u64 b) {      /* mirror left-right */
    u64 o = 0, m = (1ULL << C) - 1;
    for (int r = 0; r < R; r++) o |= (u64)revt[(b >> (r * S)) & m] << (r * S);
    return o;
}
static u64 vflip(u64 b) {      /* mirror top-bottom */
    u64 o = 0, m = (1ULL << C) - 1;
    for (int r = 0; r < R; r++) o |= ((b >> (r * S)) & m) << ((R - 1 - r) * S);
    return o;
}
static u64 canon(u64 b) {
    /* dead cells (no empty orthogonal neighbour) can never be covered: drop them */
    u64 nb = (b << 1) | (b >> 1) | (b << S) | (b >> S);
    b &= nb;
    if (!usesym) return b;
    u64 h = hflip(b), v = vflip(b), hv = vflip(h), m = b;
    if (h < m) m = h;
    if (v < m) m = v;
    if (hv < m) m = hv;
    return m;
}
static u64 hashk(u64 k) { k ^= k >> 33; k *= 0xff51afd7ed558ccdULL; k ^= k >> 33; k *= 0xc4ceb9fe1a85ec53ULL; k ^= k >> 33; return k; }

/* returns 1 if player to move wins (b canonical) */
static int win(u64 b, int n) {
    nodes++;
    u64 key = b | ((u64)n << 56);
    u64 h = hashk(key) & ttmask & ~3ULL;      /* 4-way bucket */
    for (int i = 0; i < 4; i++) {
        u64 e = tt[h + i];
        if ((e >> 63) && (e & ~(3ULL << 62)) == key) return (e >> 62) & 1;
    }
    u64 hm = b & (b >> 1), vm = b & (b >> S);
    int res = 0;
    if (!hm && !vm && n == 0) {
#ifdef FAULT
        res = 0;      /* planted fault: normal-play rule */
#else
        res = 1;      /* misere: no move, mover wins */
#endif
        goto store;
    }
    for (int k = 0; k < n; k++) if (!win(b, k)) { res = 1; goto store; }
    while (hm) { u64 c = hm & -hm; hm ^= c; if (!win(canon(b & ~(c | (c << 1))), n)) { res = 1; goto store; } }
    while (vm) { u64 c = vm & -vm; vm ^= c; if (!win(canon(b & ~(c | (c << S))), n)) { res = 1; goto store; } }
store:;
    /* replace the entry with fewest empty cells (cheapest to recompute) */
    int best = 0, bc = 99;
    for (int i = 0; i < 4; i++) {
        u64 e = tt[h + i];
        if (!(e >> 63)) { best = i; break; }
        int pc = __builtin_popcountll(e & ((1ULL << 56) - 1));
        if (pc < bc) { bc = pc; best = i; }
    }
    tt[h + best] = key | (1ULL << 63) | ((u64)res << 62);
    return res;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: mcram R C NMAX [log2tt] [nosym]\n"); return 2; }
    R = atoi(argv[1]); C = atoi(argv[2]); int nmax = atoi(argv[3]);
    int lg = argc > 4 ? atoi(argv[4]) : 22;
    if (argc > 5 && !strcmp(argv[5], "nosym")) usesym = 0;
    S = C + 1;
    if (R * S > 56 || C > 16 || nmax > 63) { fprintf(stderr, "board too big\n"); return 2; }
    for (int x = 0; x < (1 << C); x++) { int y = 0; for (int i = 0; i < C; i++) if (x >> i & 1) y |= 1 << (C - 1 - i); revt[x] = y; }
    FULL = 0; for (int r = 0; r < R; r++) FULL |= ((1ULL << C) - 1) << (r * S);
    ttmask = (1ULL << lg) - 1;
    tt = calloc(1ULL << lg, 8); if (!tt) { fprintf(stderr, "no memory\n"); return 2; }
    u64 b0 = canon(FULL);
    int val = -1;
    clock_t t0 = clock();
    for (int n = 0; n <= nmax; n++) {
        int w = win(b0, n);
        printf("%dx%d + *%d : %s  (nodes %llu, %.1fs)\n", R, C, n, w ? "N (first player wins)" : "P (second player wins)",
               (unsigned long long)nodes, (double)(clock() - t0) / CLOCKS_PER_SEC);
        fflush(stdout);
        if (!w) { val = n; break; }
    }
    printf("RESULT %dx%d misere value %d\n", R, C, val);
    return 0;
}
