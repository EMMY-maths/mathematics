"""Independent brute force: count n < p^D with p | numerator(H_n), by depth (number of base-p digits).
python -I brute.py p D. Uses H_n = sum_a p^-a S_a, S_a = sum of 1/u over k = p^a u <= n, mod p^K."""
import sys
p, D = int(sys.argv[1]), int(sys.argv[2])
K = D + 8
M = p ** K
S = [0] * (D + 1)
gens = [0] * (D + 1)
for n in range(1, p ** D):
    a, u = 0, n
    while u % p == 0: u //= p; a += 1
    S[a] = (S[a] + pow(u, -1, M)) % M
    x = sum(S[i] * p ** (D - i) for i in range(D + 1)) % M  # p^D * H_n mod p^K
    if x % p ** (D + 1) == 0:  # v_p(H_n) >= 1
        d, m = 0, n
        while m: m //= p; d += 1
        gens[d] += 1
print(p, "brute gens by digits:", gens[1:], "total", sum(gens))
