"""For every prime 3 < p < N: M_p (largest fibre of H_r mod p, r = 0..p-1) and Z_p = #{1<=k<=p-1 : p | H_k}.
Prints distributions and records. Checked against fiber.py values (127 -> 8, 1381 -> 10, 2113 -> Z = 9)."""
import sys, numpy as np, numba, time
@numba.njit(cache=False)
def one(p, inv, c):
    inv[1] = 1
    for k in range(2, p): inv[k] = (p - (p//k) * inv[p % k]) % p
    for i in range(p): c[i] = 0
    c[0] = 1; h = 0; z = 0
    for r in range(1, p):
        h = (h + inv[r]) % p; c[h] += 1
        if h == 0: z += 1
    m = 0
    for i in range(p):
        if c[i] > m: m = c[i]
    return m, z
N = int(sys.argv[1]); s = np.ones(N+1, np.bool_); s[:2] = False
for i in range(2, int(N**.5)+1):
    if s[i]: s[i*i::i] = False
inv = np.zeros(N, np.int64); c = np.zeros(N, np.int64)
assert one(127, inv, c)[0] == 8 and one(1381, inv, c)[0] == 10 and one(2113, inv, c)[1] == 9
from collections import Counter
Md, Zd = Counter(), Counter(); bm = bz = 0; t = time.time()
for p in np.nonzero(s)[0]:
    if p < 5: continue
    m, z = one(int(p), inv, c); Md[m] += 1; Zd[z] += 1
    if m > bm: bm = m; print("M record", p, m, flush=True)
    if z > bz: bz = z; print("Z record", p, z, flush=True)
print("M distribution", sorted(Md.items())); print("Z distribution", sorted(Zd.items()))
print("primes", sum(Md.values()), "seconds", round(time.time()-t))
