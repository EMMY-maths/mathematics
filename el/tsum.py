# Sum over primes p in (P,2P] of T_p(D) = #{(d,e,a): 1<=d<e<=D, a mod p, f_d'(a)=f_e'(a)=0 mod p}, f_d=(X+1)..(X+d).
# Compare with D^4 (what the 3/5 proof pays) and D^2/log P (referee heuristic).
import sys, math, numpy as np
from sympy import primerange, symbols, prod, diff, Poly
X = symbols('X')
def coeffs(d): return [int(c) for c in Poly(diff(prod([X+i for i in range(1, d+1)]), X), X).all_coeffs()]
Dmax = 12; C = {d: coeffs(d) for d in range(1, Dmax+1)}
def T(p, D):
    a = np.arange(p, dtype=np.int64); Z = {}
    for d in range(2, D+1):
        v = np.zeros(p, dtype=np.int64)
        for c in C[d]: v = (v*a + c % p) % p
        Z[d] = v == 0
    return sum(int(np.count_nonzero(Z[d] & Z[e])) for d in range(2, D+1) for e in range(d+1, D+1))  # d=1: f_1'=1, no roots
for P in (2000, 8000, 32000):
    ps = list(primerange(P+1, 2*P+1))
    for D in (4, 6, 8, 12):
        s = sum(T(p, D) for p in ps)
        print(f"P={P} D={D} primes={len(ps)} sumT={s}  /D^2={s/D**2:.2f}  /D^4={s/D**4:.4f}  D^2/logP={D*D/math.log(P):.1f}", flush=True)
