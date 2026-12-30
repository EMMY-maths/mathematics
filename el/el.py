"""Eswarathasan-Levine, fast version: J_p = {n : p | numerator(H_n)} by Boyd's tree with p-adic arithmetic.
H_n = S(n) + H_m / p, n = p*m + r0, S(n) = sum of 1/k for k <= n, p not dividing k.
S(n) mod p^K by expanding 1/(k p + r) = sum_j (-k p)^j / r^(j+1):
  full blocks:  sum_j (-p)^j * P_j(m) * A_{j+1},  P_j(m) = sum_{k<m} k^j (Faulhaber), A_i = sum_{r<p} r^-i
  last block:   sum_j (-m p)^j * C_{j+1}(r0),     C_i(r0) = sum_{r<=r0} r^-i
P_j(m) may carry p in its Bernoulli denominators once j >= p - 1, but (-p)^j outweighs it; tables are kept at
precision PREC (well above any K used) and the j-sum runs to K + 4. Children of n are p n + r, r = 0..p-1; only children of
members (or of n < p) can be members, since v_p(H_m / p) < 0 otherwise.
usage: python -I el.py P [MAXNODES]      prints p, |J_p|, max element, nodes checked; or INCOMPLETE."""
import sys
from fractions import Fraction
from math import comb

def bernoulli(n):  # B_0..B_n with B_1 = -1/2
    B = [Fraction(0)] * (n + 1)
    for i in range(n + 1):
        B[i] = Fraction(1) if i == 0 else -sum(comb(i + 1, k) * B[k] for k in range(i)) / (i + 1)
    return B

class Tree:
    def __init__(self, p, kmax):
        self.p, self.kmax, self.mod = p, kmax, p ** kmax
        M = self.mod
        self.B = bernoulli(kmax + 6)
        inv = [0] + [pow(r, -1, M) for r in range(1, p)]
        self.C = []  # C[i][r0] = sum_{r<=r0} r^-i mod p^kmax, i = 1..kmax
        for i in range(kmax + 1):
            row, s = [0], 0
            for r in range(1, p):
                s = (s + pow(inv[r], i, M)) % M; row.append(s)
            self.C.append(row)
        # Full blocks as ONE polynomial in m (p-adic analysis: S is analytic in m), built once per prime:
        # F(m) = sum_j (-p)^j A_{j+1} P_j(m), coefficient of m^e collected from Faulhaber's formula.
        F = [Fraction(0)] * (kmax + 2)
        for j in range(kmax - 1):
            w = Fraction((-p) ** j * self.C[j + 1][p - 1], j + 1)
            for i in range(j + 1):
                F[j + 1 - i] += w * comb(j + 1, i) * self.B[i]
        self.F = [f.numerator * pow(f.denominator, -1, M) % M for f in F]
        self.memo = {}

    def P(self, j, m):  # sum_{k=0}^{m-1} k^j, exact
        return sum(comb(j + 1, i) * self.B[i] * m ** (j + 1 - i) for i in range(j + 1)) / (j + 1)

    def S(self, n, K):
        p = self.p; M = p ** K
        m, r0 = divmod(n, p)
        s = 0
        assert K + 6 < self.kmax, "raise PREC"
        for e in reversed(range(len(self.F))):  # Horner, F(m) mod p^K
            s = (s * m + self.F[e]) % M
        for j in range(K + 4):
            s += ((-m * p) ** j) * self.C[j + 1][r0]
        return s % M

    def H(self, n, K):  # H_n mod p^K; requires v_p(H_n) >= 0
        key = (n, K)
        if key in self.memo: return self.memo[key]
        p = self.p
        if n < p:
            h = sum(Fraction(1, k) for k in range(1, n + 1)) if n else Fraction(0)
            v = h.numerator * pow(h.denominator, -1, p ** K) % p ** K
        else:
            m = n // p
            hm = self.H(m, K + 1)
            assert hm % p == 0, "parent not in J_p"
            v = (self.S(n, K) + hm // p) % p ** K
        self.memo[key] = v
        return v

def J(p, maxnodes=10 ** 6, kmax=60):
    try:
        return J1(p, maxnodes, kmax)
    except AssertionError as e:
        if "raise PREC" not in str(e): raise
        return J(p, maxnodes, 2 * kmax)  # deeper tree: redo with more p-adic digits

def J1(p, maxnodes, kmax):
    t = Tree(p, kmax)
    members, checked = [], 0
    roots = [n for n in range(1, p) if t.H(n, 1) == 0]
    members += roots
    frontier = roots[:]
    while frontier:
        m = frontier.pop()
        for r in range(p):
            n = p * m + r
            checked += 1
            if checked > maxnodes: return None, members, checked
            if t.H(n, 1) == 0:
                members.append(n); frontier.append(n)
    return sorted(members), members, checked

if __name__ == "__main__":
    # self-check against the exact-rational results (jp.py) and published J_7
    assert J(3)[0] == [2, 7, 22], J(3)
    assert J(5)[0] == [4, 20, 24], J(5)
    assert J(7)[0] == [6, 42, 48, 295, 299, 337, 341, 2096, 2390, 14675, 16731, 16735, 102728]
    p = int(sys.argv[1]); mx = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 6
    j, members, checked = J(p, mx)
    if j is None: print(p, "INCOMPLETE", len(members), "members so far,", checked, "nodes"); sys.exit()
    print(p, len(j), max(j), checked, j if len(j) <= 20 else "")
