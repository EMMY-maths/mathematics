"""Tree walk for EL twins T_n(a) = sum_{k=0..n} 1/(k+a), a = r/(p-1), 1 <= r <= p-1 (r = p-1 is H_(n+1)).
Work with U_n = T_n / (p-1) = sum_{k=0..n} 1/c_k, c_k = (p-1)k + r (same p-adic valuation as T_n).
Terms with p | c_k are k = r + p*j, c = p*((p-1)j + r), so they sum to U_m / p with m = (n - r) // p (n >= r).
Hence U_n = S(n) + U_m / p, S(n) = sum over k <= n, k != r mod p of 1/c_k; the parent of n is m, the children of m
are n = p*m + r + d, d = 0..p-1; roots are n < r (no p-terms). Members: v_p(U_n) >= 1.
S(n) mod p^K: k = p*q + s, c = u_s + p(p-1)q, u_s = (p-1)s + r, 1/c = sum_j (-p(p-1)q)^j / u_s^(j+1):
  full blocks q < Q:  sum_j (-p(p-1))^j * A_{j+1} * P_j(Q),  A_i = sum_{s != r} u_s^-i,  P_j(Q) = sum_{q<Q} q^j
  last block q = Q:   sum_j (-p(p-1)Q)^j * C_{j+1}(s0),     C_i(s0) = sum_{s <= s0, s != r} u_s^-i
with Q, s0 = divmod(n, p). Exact fractions, then reduced mod p^K (asserts no p in the denominator).
usage: python -I twintree.py P R [MAXNODES]"""
import sys
from fractions import Fraction
from math import comb

def bernoulli(n):
    B = [Fraction(0)] * (n + 1)
    for i in range(n + 1):
        B[i] = Fraction(1) if i == 0 else -sum(comb(i + 1, k) * B[k] for k in range(i)) / (i + 1)
    return B

B = bernoulli(80)

def P(j, Q):  # sum_{q=0}^{Q-1} q^j
    return sum(comb(j + 1, i) * B[i] * Q ** (j + 1 - i) for i in range(j + 1)) / (j + 1)

class Twin:
    def __init__(self, p, r):
        self.p, self.r, self.memo = p, r, {}
        self.u = [Fraction(1, (p - 1) * s + r) if s != r else Fraction(0) for s in range(p)]

    def S(self, n, K):
        p, r = self.p, self.r
        Q, s0 = divmod(n, p)
        J = K + 4
        tot = Fraction(0)
        for j in range(J):
            w = Fraction((-p * (p - 1)) ** j)
            A = sum(x ** (j + 1) for x in self.u)
            C = sum(x ** (j + 1) for x in self.u[: s0 + 1])
            tot += w * (A * P(j, Q) + Fraction(Q) ** j * C)
        M = p ** K
        assert tot.denominator % p, "p in denominator: raise J"
        return tot.numerator * pow(tot.denominator, -1, M) % M

    def U(self, n, K):  # U_n mod p^K, requires v_p(U_n) >= 0
        key = (n, K)
        if key in self.memo: return self.memo[key]
        p, r = self.p, self.r
        if n < r:
            h = sum(Fraction(1, (p - 1) * k + r) for k in range(n + 1))
            v = h.numerator * pow(h.denominator, -1, p ** K) % p ** K
        else:
            m = (n - r) // p
            um = self.U(m, K + 1)
            assert um % p == 0, "parent not a member"
            v = (self.S(n, K) + um // p) % p ** K
        self.memo[key] = v
        return v

def family(p, r, maxnodes=10 ** 5):
    t = Twin(p, r)
    roots = [n for n in range(r) if t.U(n, 1) == 0]
    members, frontier, checked = roots[:], roots[:], 0
    while frontier:
        m = frontier.pop()
        for d in range(p):
            n = p * m + r + d
            checked += 1
            if checked > maxnodes: return None, members, checked
            if t.U(n, 1) == 0: members.append(n); frontier.append(n)
    return sorted(members), members, checked

if __name__ == "__main__":
    # self-checks: r = p-1 is H_(n+1), so its family is J_p - 1 (J_3 = {2,7,22}, J_5 = {4,20,24}, J_7 known)
    assert family(3, 2)[0] == [1, 6, 21]
    assert family(5, 4)[0] == [3, 19, 23]
    assert family(7, 6)[0] == [n - 1 for n in [6, 42, 48, 295, 299, 337, 341, 2096, 2390, 14675, 16731, 16735, 102728]]
    p, r = int(sys.argv[1]), int(sys.argv[2]); mx = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 5
    j, members, checked = family(p, r, mx)
    if j is None: print(p, r, "INCOMPLETE", len(members), "members so far,", checked, "nodes", flush=True); sys.exit()
    print(p, r, "size", len(j), "max", max(j) if j else None, "nodes", checked, j if len(j) <= 40 else "", flush=True)
