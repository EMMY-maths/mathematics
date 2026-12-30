"""A 'change the rules' idea (27 Dec 2026): which n <= N have p dividing the numerator of a variant sum?
  s = power: S_n = sum_{k<=n} sign(k) / k^s;  alt = 1 gives signs +,-,+,- (alternating harmonic).
Direct p-adic summation: T = S_n * p^V (mod p^(V+K)), V = s * floor(log_p N); then v_p(S_n) = v_p(T) - V.
Control: s = 1, alt = 0 must reproduce J_3 = {2, 7, 22}, J_5 = {4, 20, 24} (n >= 1).
usage: python -I variants.py N P1 P2 ...   prints, per variant and prime: count, largest member, members by base-p length."""
import sys

def members(p, N, s=1, alt=0, K=3):
    L = 0
    while p ** (L + 1) <= N:
        L += 1
    V = s * L
    mod = p ** (V + K)
    T, out = 0, []
    for k in range(1, N + 1):
        u, e = k, 0
        while u % p == 0:
            u //= p; e += 1
        term = p ** (V - s * e) * pow(u, -s, mod) % mod
        T = (T - term if alt and k % 2 == 0 else T + term) % mod
        if T % p ** (V + 1) == 0:
            out.append(k)
    return out

assert members(3, 30) == [2, 7, 22] and members(5, 30) == [4, 20, 24]

if __name__ == "__main__":
    N = int(sys.argv[1]); ps = [int(a) for a in sys.argv[2:]]
    for name, s, alt in [("H (control)", 1, 0), ("squares", 2, 0), ("cubes", 3, 0), ("alternating", 1, 1)]:
        for p in ps:
            m = members(p, N, s, alt)
            lens = {}
            for n in m:
                d = 0; x = n
                while x:
                    x //= p; d += 1
                lens[d] = lens.get(d, 0) + 1
            print(f"{name:12} p={p:3} count={len(m):5} largest={m[-1] if m else '-'} by_length={dict(sorted(lens.items()))}", flush=True)
