/* Large-scale checks for j = 2.

   crossing N M: float sum of h_2(n) = sum 1/(k H_k) up to n = N; prints the last n with h_2(n) < M
                 and the first with h_2(n) > M (long double; see README for the error margin).
   degen P:      is the prime P "non-degenerate", i.e. does no k <= P-2 have P^2 dividing the numerator
                 of H_k?  Works mod P^2 with H_k = A_k / B_k, A_k = k A_{k-1} + B_{k-1}, B_k = k B_{k-1}
                 (B_k = k! is a unit for k < P). Also checks Wolstenholme: P^2 | A_{P-1}.
                 Non-degenerate implies v_P(h_2(n)) = -v_P(H_{P-1}) < 0 for P-1 <= n < 2P (README).
   Build: gcc -O2 -o big big.c -lm */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
typedef unsigned __int128 u128;

static u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }

int degen(u64 p) {
    u64 m = p * p, A = 0, B = 1;  /* H_0 = 0/1 */
    long hits = 0;
    for (u64 k = 1; k <= p - 1; k++) {
        A = (mulmod(A, k % m, m) + B) % m;
        B = mulmod(B, k % m, m);
        if (A == 0 && k <= p - 2) {
            hits++;
            printf("  tie: p^2 divides num H_%llu\n", k);
        }
    }
    printf("p=%llu wolstenholme=%s ties=%ld\n", p, A == 0 ? "ok" : "FAILED", hits);
    return A == 0 && hits == 0;
}

int main(int argc, char **argv) {
    if (argc == 4 && !strcmp(argv[1], "crossing")) {
        u64 N = strtoull(argv[2], 0, 10);
        long double M = strtold(argv[3], 0), H = 0, h = 0, c = 0;
        u64 last = 0;
        for (u64 k = 1; k <= N; k++) {
            H += 1.0L / k;
            long double t = 1.0L / (k * H), y = t - c, s = h + y;  /* Kahan sum */
            c = (s - h) - y; h = s;
            if (h < M) last = k;
            else { printf("last below %Lg: n=%llu h=%.15Lf; first above: n=%llu h=%.15Lf\n",
                          M, last, h - t, k, h); return 0; }
        }
        printf("no crossing up to %llu, h_2=%.15Lf\n", N, h);
        return 0;
    }
    if (argc == 3 && !strcmp(argv[1], "degen")) return degen(strtoull(argv[2], 0, 10)) ? 0 : 1;
    if (argc == 2 && !strcmp(argv[1], "selftest")) {
        /* known: p = 11 ties (H_7 = 363/140, 11^2 | 363); p = 13 does not */
        int a = degen(11), b = degen(13);
        printf("selftest %s\n", (!a && b) ? "PASS" : "FAIL");
        return !( !a && b);
    }
    fprintf(stderr, "usage: big crossing N M | big degen P | big selftest\n");
    return 2;
}
