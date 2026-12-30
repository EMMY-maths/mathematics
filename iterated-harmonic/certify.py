"""Rigorous bounds for h_2(M) = sum_{k<=M} 1/(k H_k) at large M, replacing the floating-point crossing.

usage: python certify.py [N]   (default N = 100000)

Method:
- The head h_2(N) is computed in interval arithmetic (mpmath.iv), so it is a certified enclosure.
- For k > N, the bounds ln k + gamma < H_k < ln k + gamma + 1/(2k) <= ln k + gamma + d, with d = 1/(2N),
  give 1/(k(ln k + gamma + d)) < 1/(k H_k) < 1/(k(ln k + gamma)).
- Both bounding functions g are positive and decreasing for x >= N. So
  int_{N+1}^{M+1} g <= sum_{k=N+1}^{M} g(k) <= int_N^M g,
  and int dx/(x(ln x + c)) = ln(ln x + c).
- gamma and the logarithms are taken as mpmath intervals too.

The script prints the enclosures for h_2 at the ends of the windows [p-1, 2p) that are used, and asserts the
inequalities the argument needs.
"""
import sys
from mpmath import iv

iv.dps = 30
N = int(sys.argv[1]) if len(sys.argv) > 1 else 100000

H = iv.mpf(0); S = iv.mpf(0)
for k in range(1, N + 1):
    H += iv.mpf(1) / k
    S += iv.mpf(1) / (k * H)
g = iv.euler; d = iv.mpf(1) / (2 * N)

def upper(M):  # certified upper bound for h_2(M), M > N
    return (S + iv.log(iv.log(M) + g) - iv.log(iv.log(N) + g)).b

def lower(M):  # certified lower bound for h_2(M), M > N
    return (S + iv.log(iv.log(M + 1) + g + d) - iv.log(iv.log(N + 1) + g + d)).a

print(f"N = {N}: h_2(N) in [{S.a}, {S.b}]")
checks = []
for p in (2500000001, 2000000011):
    lo_end, hi_end = p - 1, 2 * p - 1
    u, l = upper(lo_end), lower(hi_end)
    print(f"p = {p}: h_2({lo_end}) <= {u}   h_2({hi_end}) >= {l}")
    checks.append((p, u < 4, l > 4))
for p, a, b in checks:
    print(f"p = {p}: h_2(p-1) < 4: {a};  h_2(2p-1) > 4: {b};  window certified: {a and b}")
# The argument needs at least one prime whose window is certified.
assert checks[0][1] and checks[0][2], "window of p = 2,500,000,001 not certified"
# Self-check of the method: on a small M the bounds must enclose the exact interval sum.
M = 2 * N
H2 = H; S2 = S
for k in range(N + 1, M + 1):
    H2 += iv.mpf(1) / k; S2 += iv.mpf(1) / (k * H2)
assert lower(M) <= S2.a and S2.b <= upper(M), "bounds fail to enclose the exact sum at M = 2N"
print(f"self-check at M = {M}: {lower(M)} <= h_2(M) in [{S2.a}, {S2.b}] <= {upper(M)}  PASS")
