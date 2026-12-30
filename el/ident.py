# Check the identity proposed by an AI reviewer: |Res(f_d', f_e')| = |Res(f_d', f_d)| * |Res(f_d', g')|, g = (X+d+1)...(X+e), and |Res(f_d',f_d)| = (prod_{k<d} k!)^2.
from sympy import symbols, prod, diff, Poly, resultant, factorial
X = symbols('X')
for d, e in [(3, 5), (4, 9), (5, 7), (6, 11), (7, 8), (8, 12)]:
    fd = prod([X+i for i in range(1, d+1)]); fe = prod([X+i for i in range(1, e+1)]); g = prod([X+i for i in range(d+1, e+1)])
    L = abs(resultant(diff(fd, X), diff(fe, X), X)); D0 = abs(resultant(diff(fd, X), fd, X))
    Rg = abs(resultant(diff(fd, X), diff(g, X), X)) if e > d+1 else 1
    F = prod([factorial(k) for k in range(1, d)])**2
    assert L == D0*Rg and D0 == F, (d, e); print(d, e, "ok", Rg)
