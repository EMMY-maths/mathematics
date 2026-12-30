# Dial: S_n(a) = sum_{k=1..n} 1/(k+a) with a = r/(p-1), r = 0..p-1. These a are the fixed points of the digit map
# a -> (a + (-a mod p))/p, so each S(a) has the same self-similar tree as EL (r = 0 is H_n, r = p-1 is H_(n+1) - 1).
# FIX 29 Dec: for r >= 1 the self-similar sum starts at k = 0 (T_n(a) = sum_{k=0..n} 1/(k+a)); terms k = r + p*j
# map to (1/p) * 1/(j+a), so the k = 0 term 1/a is needed for the fixed point to hold exactly.
# J(a) = {1 <= n <= N : v_p(S_n(a)) >= 1}. Up to the factor (p-1): S_n(a) = (p-1) * sum 1/((p-1)k + r).
# Exact p-adic: X_n = p^V * sum mod p^(K+V), v_p(S_n) = v_p(X_n) - V.
import sys, numpy as np
p, L = int(sys.argv[1]), int(sys.argv[2]); N = p**L - 1; V = L + 1; K = 4; M = p**(K+V)
BIG = M * N >= 2**63  # big p: plain Python ints
def vp(x):
    v = 0
    while x % p == 0 and v < K+V: x //= p; v += 1
    return v
for r in range(p):
    terms = [0]*N if BIG else np.empty(N, dtype=np.int64)
    k0 = 0 if r else 1  # r = 0 is EL (k from 1)
    for i in range(N):
        k = k0 + i; c = (p-1)*k + r; e = 0
        while c % p == 0: c //= p; e += 1
        terms[i] = (p**(V-e) * pow(c, -1, M)) % M
    if BIG:
        X, s = [], 0
        for x in terms: s = (s + x) % M; X.append(s)
    else:
        X = np.cumsum(terms) % M  # max partial sum < N*M < 2^63
    # X[i] = sum of the first i+1 terms: EL H_(i+1); twin T_i(a)
    J = [i+1 if r == 0 else i for i in range(N) if vp(int(X[i])) - V >= 1]
    if r == p-1: JP = J  # T_n(1) = H_(n+1): must equal J_p shifted by 1
    lev = [sum(1 for n in J if p**j <= n < p**(j+1)) for j in range(L)]
    print(f"p={p} r={r} a={r}/{p-1} |J|<=N={len(J)} per level {lev}" + ("  (EL)" if r == 0 else ""), flush=True)
    if r == p-1: assert [n+1 for n in JP] == J0[:len(JP)], (JP, J0)
    if r == 0: J0 = J
    if r == 0 and p == 3: assert J == [2, 7, 22], J  # known J_3
