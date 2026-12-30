# Fable experiment B: where log|Res(f_d',f_e')| sits: primes <= D, (D, D^2.5], larger.
import math
from sympy import symbols, prod, diff, Poly, resultant, factorint
X = symbols('X'); D = 24
f = {d: Poly(diff(prod([X+i for i in range(1, d+1)]), X), X) for d in range(2, D+1)}
for (d, e) in [(5, 9), (8, 13), (10, 17), (12, 20), (15, 22), (20, 24), (23, 24)]:
    R = abs(int(resultant(f[d], f[e]))); L = math.log(R)
    small = 0.0; mid = 0.0
    # pull out primes <= D^2.5 by trial division; remainder is "large"
    n = R; lim = int(D**2.5)
    for q in range(2, lim+1):
        if n % q: continue
        if any(q % s == 0 for s in range(2, int(q**0.5)+1)): continue
        v = 0
        while n % q == 0: n //= q; v += 1
        if q <= D: small += v*math.log(q)
        else: mid += v*math.log(q)
    print(f"d={d} e={e} log|Res|={L:.0f}  primes<=D: {small/L:.3f}  (D,D^2.5]: {mid/L:.3f}  larger: {math.log(n)/L if n > 1 else 0:.3f}", flush=True)
