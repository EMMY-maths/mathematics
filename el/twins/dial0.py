# Check the level-0 lemma for twins T_i(a), a = r/(p-1), 1 <= r <= p-1, i < p:
# member iff i < r and p | numerator of sum_{j=r-i}^{r} 1/j. Direct check uses exact fractions.
from fractions import Fraction as F
from sympy import primerange
bad = 0; nchk = 0
for p in primerange(3, 120):
    for r in range(1, p):
        a = F(r, p-1); s = F(0); direct = []
        for i in range(p):
            s += 1/(i + a)
            num, den = s.numerator, s.denominator
            if den % p and num % p == 0: direct.append(i)
        pred = [i for i in range(r) if sum(F(1, j) for j in range(r-i, r+1)).numerator % p == 0]
        nchk += 1; bad += direct != pred
print("checked", nchk, "(p, r) pairs, mismatches", bad)
