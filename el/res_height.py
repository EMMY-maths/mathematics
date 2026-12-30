# Measure log|Res(f_d', f_e')| against the Hadamard scale d*e*log(e), f_d = (X+1)...(X+d).
import sys, math
from sympy import symbols, prod, diff, resultant, Poly
sys.stdout.reconfigure(encoding='utf8')
X = symbols('X')
D = int(sys.argv[1]) if len(sys.argv) > 1 else 14
fp = {d: Poly(diff(prod([X + i for i in range(1, d + 1)]), X), X) for d in range(1, D + 1)}
tot = 0.0
for e in range(2, D + 1):
    row = []
    for d in range(1, e):
        R = int(resultant(fp[d].as_expr(), fp[e].as_expr(), X))
        assert R != 0
        lr = math.log(abs(R)); tot += lr
        row.append(lr / (d * e * math.log(e + 1)))
    print(e, "min %.3f max %.3f" % (min(row), max(row)))
print("total log|R| over pairs:", round(tot), " D^4 log D scale:", round(D**4 * math.log(D)))
