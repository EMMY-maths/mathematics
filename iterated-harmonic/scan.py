"""Exact scan of the iterated harmonic numbers h_j(n) (Ash, Ash, Ash and Plaza, arXiv 2303.02832).
h_1(n) = sum 1/k;  h_j(n) = sum_{k<=n} 1/(k h_1(k) ... h_{j-1}(k)).
Prints, for each j, any n in 2..N with h_j(n) an integer (the conjecture says none), and the
2- and 3-adic valuation of the reduced denominator at each n.
Usage: python scan.py N J
"""
import sys
from fractions import Fraction as F

def v(x, p):
    c = 0
    while x % p == 0:
        x //= p; c += 1
    return c

def scan(N, J):
    D = [F(k) for k in range(N + 1)]          # D_1(k) = k
    out = {}
    for j in range(1, J + 1):
        h, s = [F(0)] * (N + 1), F(0)
        for k in range(1, N + 1):
            s += 1 / D[k]; h[k] = s
        out[j] = h
        D = [D[k] * h[k] for k in range(N + 1)]  # D_{j+1}(k) = D_j(k) h_j(k)
    return out

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    J = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    H = scan(N, J)
    assert H[1][4] == F(25, 12) and all(H[j][2] == 1 + F(1, j + 1) for j in H)  # h_j(2) = 1 + 1/(j+1)
    for j in range(2, J + 1):
        ints = [n for n in range(2, N + 1) if H[j][n].denominator == 1]
        v2 = "".join(str(min(v(H[j][n].denominator, 2), 9)) for n in range(2, N + 1))
        v3 = "".join(str(min(v(H[j][n].denominator, 3), 9)) for n in range(2, N + 1))
        print(f"j={j} integers in 2..{N}: {ints or 'none'}")
        print(f"  v2(denominator), n=2..{N}: {v2}")
        print(f"  v3(denominator), n=2..{N}: {v3}")
