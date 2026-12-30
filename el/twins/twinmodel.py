# Compare twin family sizes (p = 17..31) with the coin-flip model: same level-0 roots, then each member has
# Binomial(p, 1/p) children (critical Galton-Watson). Roots taken from the real level 0 (members n < r).
import re, random, sys
sys.path.insert(0, 'twins'); from twintree import Twin  # run from el/
rows = [l.split() for l in open("out/twintree2.txt")]
real, roots = [], []
for l in open("out/twintree2.txt"):
    t = l.split(); p, r, size = int(t[0]), int(t[1]), int(t[3])
    tw = Twin(p, r)  # level-0 roots computed directly (lists in the file are cut off for big families)
    real.append(size); roots.append((p, sum(1 for n in range(r) if tw.U(n, 1) == 0)))
def sim(p, k, cap=10**5):
    tot = front = k
    while front and tot < cap:
        c = sum(1 for _ in range(front * p) if random.random() < 1 / p); tot += c; front = c
    return tot
random.seed(1)
S = [[sim(p, k) for p, k in roots] for _ in range(200)]
for th in (1, 10, 50, 200):
    obs = sum(s >= th for s in real); mod = sum(sum(s >= th for s in run) for run in S) / 200
    print(f"families with size >= {th}: real {obs}, model mean {mod:.1f} (of {len(real)})")
print("total members: real", sum(real), "model median", sorted(sum(r) for r in S)[100])
