"""M_p = largest number of r in 0..p-1 (H_0 = 0) sharing one value of H_r mod p.
In J_p every member has at most M_p children (a child r of n needs H_r = -H_n/p mod p, one fixed value),
so #J_p(x) <= C x^(log M_p / log p). Sanna/Wu-Chen bound M_p by about p^(2/3) for all p."""
import sys, math
from collections import Counter
def primes(N):
    s = bytearray([1])*(N+1); s[0:2] = b'\0\0'
    for i in range(2, int(N**.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(3, N+1) if s[i]]
def M(p):
    inv = [0, 1] + [0]*(p-2)
    for k in range(2, p): inv[k] = (p - (p//k) * inv[p % k]) % p
    h = 0; c = Counter([0])
    for r in range(1, p): h = (h + inv[r]) % p; c[h] += 1
    return max(c.values())
for p in (5, 7, 11, 13):
    from fractions import Fraction
    hs = [sum(Fraction(1, k) for k in range(1, r+1)) for r in range(1, p)]
    vals = [0] + [x.numerator * pow(x.denominator, -1, p) % p for x in hs]
    assert M(p) == max(Counter(vals).values()), p
N = int(sys.argv[1]); worst = {}
for p in primes(N):
    m = M(p); e = math.log(m)/math.log(p)
    if p in (83, 127, 1381, 16843) or p % 1000 < 3 or m >= max(worst.values(), default=0):
        print(p, m, round(e, 3)); worst[p] = m
