"""Exact p-adic valuations of h_2(n), for n far beyond what full fractions allow.

H_k is kept as an exact fraction (cheap). Each term D_2(k) = 1/(k H_k) is exact; it is mapped to
Z/p^M after multiplying by p^S, where S bounds every pole, so the sum mod p^M is exact.
Usage: python padic.py N   (checks the formulas below for n <= N; prints every failure)
"""
import sys
from fractions import Fraction as F


def v(x, p):
    """p-adic valuation of a nonzero integer."""
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def vq(q, p):
    return v(q.numerator, p) - v(q.denominator, p)


def table(N, p):
    """v_p(h_2(n)) for n = 1..N, and (p^-v h_2(n)) mod p as a unit residue."""
    H, Hs = F(0), []
    for k in range(1, N + 1):
        H += F(1, k)
        Hs.append(H)
    D = [1 / (k * Hs[k - 1]) for k in range(1, N + 1)]
    S = max(0, max(-vq(d, p) for d in D))
    M = S + 12  # exact up to valuation +11
    mod = p ** M
    tot, out = 0, []
    for d in D:
        a, b = d.numerator, d.denominator
        e = v(b, p)
        b //= p ** e
        tot = (tot + a * p ** (S - e) * pow(b, -1, mod)) % mod
        w = v(tot, p) if tot else M
        if w - S > 8:  # deep zero: valuation above +8 is not needed for these checks
            out.append((None, 0))
            continue
        out.append((w - S, (tot // p ** w) % p))
    return out


def count(b, p, n):
    """N_b(n) = #{a >= 0 : b p^a <= n}."""
    c, x = 0, b
    while x <= n:
        c, x = c + 1, x * p
    return c


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    t2, t3, t5 = table(N, 2), table(N, 3), table(N, 5)
    # self-check against exact fractions for small n
    h = F(0); H = F(0)
    for n in range(1, 61):
        H += F(1, n); h += 1 / (n * H)
        assert t3[n - 1][0] == min(0, vq(h, 3)) or vq(h, 3) >= 0
        assert t2[n - 1][0] == vq(h, 2), n
    bad = {"2-adic parity": 0, "3-adic formula": 0, "5-adic formula": 0}
    for n in range(2, N + 1):
        # claim 1: v_2(h_2(n)) >= 0 and h_2(n) = 1 + floor(log2 n) (mod 2)
        w, u = t2[n - 1]
        par = 0 if w is None or w > 0 else 1  # None: divisible by p^M, so even
        if w is not None and w < 0 or par != (1 + n.bit_length() - 1) % 2:
            bad["2-adic parity"] += 1
        # claim 2: 3 h_2(n) = N_2 - N_7 + N_22 (mod 3)
        A = (count(2, 3, n) - count(7, 3, n) + count(22, 3, n)) % 3
        w, u = t3[n - 1]
        got = (u if w == -1 else 0) if w is not None and w >= -1 else None
        if got is None or got != A:
            bad["3-adic formula"] += 1
        # claim 3: v_5(h_2(n)) = -2 exactly when 5 does not divide N_4(n), and never below -2.
        # (A proposed mod-25 refinement, 25 h_2 = 3 N_4 + 15 N_24, fails first at n = 2500.)
        w, u = t5[n - 1]
        if n >= 4 and ((w == -2) != (count(4, 5, n) % 5 != 0) or w is not None and w < -2):
            bad["5-adic formula"] += 1
    print("n <=", N, "failures:", bad)
