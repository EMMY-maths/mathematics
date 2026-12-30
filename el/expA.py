# Fable experiment A: first moment sum_{p~P} T_p(D), T_p = sum over fibre members r <= (p-1)/2 of C(k,2),
# k = # fibre members in (r, r+D] (also on the half range). Fit theta in sum ~ D^theta. Random model: T_p ~ D^2/(4p)? per Fable.
import sys, math, numpy as np
from sympy import primerange
P = int(sys.argv[1]); nsamp = int(sys.argv[2])
ps = list(primerange(P+1, 2*P+1)); ps = ps[::max(1, len(ps)//nsamp)][:nsamp]
Ds = [d for d in (30, 60, 120, 250, 500, 1000, 2000) if d < P**(2/3)*1.01]
tot = {D: 0 for D in Ds}; pairs = {D: 0 for D in Ds}
for p in ps:
    inv = np.array([pow(i, p-2, p) for i in range(1, p)], dtype=np.int64)
    H = np.concatenate(([0], np.cumsum(inv) % p))  # H_0..H_(p-1)
    half = (p-1)//2; r = np.arange(half+1)
    order = np.lexsort((r, H[:half+1])); v = H[:half+1][order]; rs = r[order]
    for D in Ds:
        # within each value class, rs is sorted; count members in (r, r+D] via searchsorted on key value*p + r
        key = v.astype(np.int64)*p + rs
        k = np.searchsorted(key, key + D, side="right") - np.arange(len(key)) - 1
        tot[D] += int((k*(k-1)//2).sum()); pairs[D] += int(k.sum())
for D in Ds:
    print(f"P={P} primes={len(ps)} D={D} sumT={tot[D]} perprime={tot[D]/len(ps):.3f} pairs/prime={pairs[D]/len(ps):.2f} randomT={D*D/(4*1.5*P):.3f}", flush=True)
L = [(math.log(D), math.log(tot[D])) for D in Ds if tot[D] > 0]
if len(L) > 1:
    x, y = np.array(L).T; print("theta fit", np.polyfit(x, y, 1)[0])
