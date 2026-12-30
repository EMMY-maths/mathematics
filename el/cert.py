# Finiteness certificate for J_p (small p), exact rational arithmetic.
# Rule (Eswarathasan-Levine 1991, Thm 3.1 / tree): if p | num(H_n) and n >= p then p | num(H_floor(n/p)).
# So J_p is a tree rooted at the members below p; if every member found has no member child, J_p is exactly that set.
# Each child test is done directly on H_(p*n + r) for r < p (no congruence shortcut), so the certificate only uses the
# parent rule above, which holds for every prime.
import sys
from fractions import Fraction

def member(p, H):
    return H != 0 and H.numerator % p == 0

def certify(p, limit=10**6):
    Hcache = {}
    def H(n):
        if n not in Hcache:
            Hcache[n] = sum(Fraction(1, k) for k in range(1, n + 1))
        return Hcache[n]
    level = [r for r in range(1, p) if member(p, H(r))]
    found, tests = list(level), 0
    while level:
        nxt = []
        for n in level:
            for r in range(p):
                c = p * n + r
                tests += 1
                if c > limit:
                    return None
                if member(p, H(c)):
                    nxt.append(c)
        found += nxt
        level = nxt
    return sorted(found), tests

if __name__ == "__main__":
    for p in map(int, sys.argv[1:]):
        print(p, certify(p))
