"""Checks 1-3 on a tree stored by tree.py (PREFIX.rec: one pickled list per level from level 2 on,
entries (parent index in the level above, r, x mod p^3)). Level 1 = the roots, in increasing order.
usage: python -I analyze.py P PREFIX"""
import sys, pickle, math, random
from collections import Counter
import sympy

p, prefix = int(sys.argv[1]), sys.argv[2]
Hr, s = [0], 0
for r in range(1, p): s = (s + pow(r, -1, p)) % p; Hr.append(s)
mult = Counter(Hr)
roots = []
for r in range(1, p):
    h = sum(sympy.Rational(1, k) for k in range(1, r + 1))
    if int(h.p) % p == 0: roots.append((0, r, int(h.p) // p * pow(int(h.q), -1, p ** 3) % p ** 3))
levels = [roots]
with open(prefix + ".rec", "rb") as f:
    while True:
        try: L = pickle.load(f)
        except EOFError: break
        if not L: break
        levels.append(L)
D = len(levels)
Z = [len(L) for L in levels]
kids = [[0] * len(L) for L in levels]
for d in range(1, D):
    for a, _, _ in levels[d]: kids[d - 1][a] += 1
# the child-count rule: kids = mult(-h), checked on every member that has a next level computed
for d in range(D - 1):
    for i, (_, _, x) in enumerate(levels[d]): assert kids[d][i] == mult[(-x) % p], ("rule", d, i)
# height: levels of descendants below each member; alive = has a descendant at the last level
alive = [[False] * len(L) for L in levels]
alive[-1] = [True] * Z[-1]
for d in range(D - 1, 0, -1):
    for i, (a, _, _) in enumerate(levels[d]):
        if alive[d][i]: alive[d - 1][a] = True
print(f"p={p} levels={D} total={sum(Z)} last level size={Z[-1]}")
sig2 = sum(mult[(-h) % p] ** 2 for h in range(p)) / p - 1
print(f"model: variance {sig2:.3f}, size-biased mean children {1 + sig2:.3f}")

print("\n== Check 1: which members carry the depth to the last level ==")
print("level, members, with descendants at the last level, unconditioned expectation Z*2/(sigma^2 (D-d)) (the tree is conditioned to reach D, so 1 is the floor)")
for d in sorted(set([0, 1, 2, 5, 10] + list(range(0, D - 1, max(1, D // 12))) + [D - 20, D - 5, D - 2])):
    if 0 <= d < D - 1:
        na = sum(alive[d]); e = Z[d] * min(1.0, 2 / (sig2 * (D - 1 - d)))
        print(f"  {d + 1:5d} {Z[d]:6d} {na:5d} {e:8.2f}")
# size bias: children of alive members vs all members (exclude last 30 levels where the horizon distorts)
A = [kids[d][i] for d in range(D - 30) for i in range(Z[d]) if alive[d][i]]
Aall = [kids[d][i] for d in range(D - 30) for i in range(Z[d])]
print(f"mean children: alive members {sum(A) / len(A):.3f} (n={len(A)}); all members {sum(Aall) / len(Aall):.3f}")
# r of alive members: mirror side, residue classes
Rs = [levels[d][i][1] for d in range(1, D) for i in range(Z[d]) if alive[d][i]]
Rall = [levels[d][i][1] for d in range(1, D) for i in range(Z[d])]
def side(r): return "low" if r < (p - 1) / 2 else ("mid" if r == (p - 1) // 2 else "high")
print("mirror side of alive members:", dict(Counter(map(side, Rs))), " all:", dict(Counter(map(side, Rall))))
for q in (2, 3, 4, 5):
    print(f"r mod {q}: alive", sorted(Counter(r % q for r in Rs).items()), " all", sorted(Counter(r % q for r in Rall).items()))
# twins: siblings r and p-1-r, both members by the mirror rule; how often do both stay alive; same state?
both = one = same_h = pairs = expl = expl2 = 0
H2, s2 = [0], 0
for k in range(1, p): s2 = (s2 + pow(k * k, -1, p)) % p; H2.append(s2)
for d in range(1, D):
    sib = {}
    for i, (a, r, x) in enumerate(levels[d]): sib[(a, r)] = i
    for (a, r), i in sib.items():
        if r < p - 1 - r and (a, p - 1 - r) in sib:
            j = sib[(a, p - 1 - r)]; pairs += 1
            eq = levels[d][i][2] % p == levels[d][j][2] % p; same_h += eq
            pd = levels[d - 1][a][1]
            rule = H2[r] == 0 or pd == (p - 1) // 2
            expl += eq and rule; expl2 += eq and rule; assert not rule or eq, "twin rule fails"
            k = alive[d][i] + alive[d][j]
            both += k == 2; one += k == 1
print(f"twin pairs {pairs}: same h explained by the rule H2_r = 0 or parent digit (p-1)/2: {expl} of {same_h}; unexplained {same_h - expl2}")
print(f"twin pairs {pairs}: same h {same_h} (chance {pairs / p:.1f}); one twin alive {one}, both alive {both}")

print("\n== Check 2: the deepest line ==")
i = 0; line = []
for d in range(D - 1, -1, -1):
    a, r, x = levels[d][i]; line.append((r, x)); i = a
line.reverse()
L = len(line)
r_ = [r for r, _ in line]; h_ = [x % p for _, x in line]; h2 = [(x // p) % p for _, x in line]
def acf(v, k):
    m = sum(v) / len(v); c0 = sum((a - m) ** 2 for a in v)
    return sum((v[t] - m) * (v[t + k] - m) for t in range(len(v) - k)) / c0
print(f"length {L}; autocorrelation of r at lags 1..5: {[round(acf(r_, k), 3) for k in range(1, 6)]} (band +-{2 / math.sqrt(L):.3f})")
print(f"autocorrelation of h at lags 1..5: {[round(acf(h_, k), 3) for k in range(1, 6)]}")
w = [mult[(-h) % p] / p for h in range(p)]  # size-biased law of h on a surviving line
exp_sb = L - sum(1 - (1 - x) ** L for x in w)
rep_h = L - len(set(h_)); trip = L - len(set(zip(h_, h2, r_)))
print(f"repeated h values {rep_h} (uniform-h chance {L - p * (1 - (1 - 1 / p) ** L):.1f}, size-biased chance {exp_sb:.1f}); repeated (h, h2, r) {trip} (chance {L * L / (2 * p ** 3):.4f})")
# exact period search on r digits: smallest period P with r_[t] = r_[t+P] over the last half
per = [P for P in range(1, L // 2) if all(r_[t] == r_[t + P] for t in range(L // 2, L - P))]
for t in range(L):
    for u in range(t + 1, L):
        if (h_[t], h2[t], r_[t]) == (h_[u], h2[u], r_[u]):
            print(f"  repeated triple at line positions {t + 1} and {u + 1}; next r: {r_[t + 1:t + 4]} vs {r_[u + 1:u + 4]}")
print("periods of r over the last half of the line:", per[:5])
idx, spine = 0, []
for d in range(D - 1, -1, -1):
    spine.append((d, idx)); idx = levels[d][idx][0]
sk = [kids[d][ix] for d, ix in spine if d < D - 1]
print(f"children of line members: mean {sum(sk) / len(sk):.3f} (size-biased prediction {1 + sig2:.3f}); histogram {sorted(Counter(sk).items())}")
print("first 30 r digits of the line:", r_[:30])

print("\n== Check 3: the end ==")
print("last three levels: sizes", Z[-3:], "; h of last-level members in empty fibre:",
      sum(mult[(-x) % p] == 0 for _, _, x in levels[-1]), "of", Z[-1])
print(f"share of residues with no children: {sum(mult[(-h) % p] == 0 for h in range(p)) / p:.3f}")
