"""Does the prime p divide the denominator of h_2(p-1)?

Why it matters: for p <= k < 2p, v_p(H_k) = -1, so D_2(k) = 1/(k H_k) is p-integral and
h_2(n) - h_2(p-1) is p-integral for p <= n < 2p. Hence if every prime p >= 5 divides the denominator of
h_2(p-1), Bertrand's postulate (a prime in (n/2, n]) gives h_2(n) non-integral for all n >= 10, and
n < 10 is checked directly. The proof of the reduction is in README.md.

For k < p every 1/i is a p-adic unit, so H_k mod p^M needs only modular inverses: O(p) per prime.
Usage: python witness.py LO HI   (prints primes in [LO, HI] that FAIL, plus the largest v_p(H_{p-1}) seen)
"""
import sys
from sympy import primerange

M = 12  # p-adic digits kept; enough while every v_p(H_k) with k < p stays below M - 2


def v(x, p):
    c = 0
    while x and x % p == 0:
        x //= p
        c += 1
    return c


def witness(p):
    """Return (v_p(h_2(p-1)), max v_p(H_k) over k < p, how many k < p reach that max)."""
    mod = p ** M
    H, terms = 0, []
    for k in range(1, p):
        H = (H + pow(k, -1, mod)) % mod
        w = v(H, p)
        assert w < M - 2, (p, k)
        terms.append((w, k * (H // p ** w)))  # D_2(k) = p^-w / (k * unit)
    S = max(w for w, _ in terms)
    tot = sum(p ** (S - w) * pow(u, -1, mod) for w, u in terms) % mod
    return v(tot, p) - S if tot else None, S, sum(w == S for w, _ in terms)


if __name__ == "__main__":
    # self-check against exact fractions for small primes
    from fractions import Fraction as F
    for p in (5, 7, 11, 13):
        H = h = F(0)
        for k in range(1, p):
            H += F(1, k); h += 1 / (k * H)
        exact = v(h.numerator, p) - v(h.denominator, p)
        assert witness(p)[0] == exact, p
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    fails, top, shared = [], (0, 0), []
    for p in primerange(max(lo, 5), hi + 1):
        w, S, c = witness(p)
        if c > 1:
            shared.append(p)  # the pole at k = p-1 is not alone; the others could cancel it
        if w is None or w >= 0:
            fails.append(p)
        top = max(top, (S, p))
    print(f"primes {lo}..{hi}: failures {fails}; largest max v_p(H_k), k<p: {top[0]} at p = {top[1]}")
    print(f"primes where another k < p-1 ties the top valuation: {shared}")
