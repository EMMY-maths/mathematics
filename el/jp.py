"""Eswarathasan-Levine: J_p = {n >= 1 : p divides the numerator of H_n = 1 + 1/2 + ... + 1/n}. Conjectured finite.
Tree search (Boyd 1994): n = pm + r is in J_p only if m is in J_p or m < p (v_p(H_m) >= 0), since
H_{pm+r} = H_m / p + (terms with no p in the denominator). Exact rationals: slow, for checking small p only.
usage: python -I jp.py P"""
import sys
from fractions import Fraction

def H(n, cache={0: Fraction(0)}):
    k = max(i for i in cache if i <= n); h = cache[k]
    for i in range(k + 1, n + 1): h += Fraction(1, i)
    cache[n] = h; return h

def J(p):
    out, frontier = [], list(range(1, p))  # roots: m < p has v_p(H_m) = 0
    frontier = [m for m in frontier] + [0]
    seen = set()
    while frontier:
        m = frontier.pop()
        for r in range(p):
            n = p * m + r
            if n == 0 or n in seen: continue
            seen.add(n)
            if H(n).numerator % p == 0:
                out.append(n); frontier.append(n)
    return sorted(out)

if __name__ == "__main__":
    p = int(sys.argv[1]); j = J(p); print(p, len(j), j)
