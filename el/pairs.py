"""Two-sided view of the EL tree: each member n becomes a pair
   t = n read as a base-p fraction (its real path down the tree, in [1/p, 1))
   x = H_n / p as a p-adic number, shown as x mod p^2 scaled to [0, 1)
An infinite branch would be a point t whose prefixes all keep a matching x. This script draws the pairs as an SVG and
measures whether x depends on t: rank correlation, and whether members on the same branch (same top digit) share
states more often than chance.
usage: python -I pairs.py P OUT.svg"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I drops the script folder; el.py is ours
from collections import Counter
from el import Tree, J

def digits(n, p):
    d = 0
    while n:
        n //= p; d += 1
    return d

def ranks(v):
    o = sorted(range(len(v)), key=v.__getitem__); r = [0] * len(v)
    for i, k in enumerate(o):
        r[k] = i
    return r

def spearman(a, b):
    ra, rb = ranks(a), ranks(b); n = len(a); m = (n - 1) / 2
    num = sum((x - m) * (y - m) for x, y in zip(ra, rb)); den = sum((x - m) ** 2 for x in ra)
    return num / den

def main(p, out):
    j = J(p, maxnodes=10 ** 7)[0]
    assert j is not None, "raise maxnodes"
    depth = {n: digits(n, p) for n in j}
    t_ = Tree(p, 2 * max(depth.values()) + 20)
    pts = []
    for n in j:
        x = (t_.H(n, 3) // p) % (p * p)
        if depth[n] < 2:
            continue
        low = n % p ** (depth[n] - 1)  # n without its top (root) digit
        pts.append((low / p ** (depth[n] - 1), x / (p * p), depth[n], low // p ** (depth[n] - 2)))
    T = [a[0] for a in pts]; X = [a[1] for a in pts]
    rho = spearman(T, X)
    # same top digit (same root branch): do states repeat more than chance?
    top = Counter(a[3] for a in pts); st = Counter((a[3], int(a[1] * p)) for a in pts); s1 = Counter(int(a[1] * p) for a in pts)
    N = len(pts)
    same_obs = sum(c * (c - 1) for c in st.values())
    same_exp = sum(top[g] * (top[g] - 1) * sum((s1[h] / N) ** 2 for h in s1) for g in top)
    W, H = 900, 900
    col = ["#1f77b4", "#ff7f0e", "#2ca02c", "#d62728", "#9467bd", "#8c564b", "#e377c2", "#7f7f7f", "#bcbd22", "#17becf"]
    dots = "".join(f'<circle cx="{40 + a[0] * 840:.1f}" cy="{860 - a[1] * 820:.1f}" r="2" fill="{col[a[2] % 10]}"/>' for a in pts)
    with open(out, "w", encoding="utf-8") as f:
        f.write(f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}"><rect width="100%" height="100%" fill="white"/>'
                f'<text x="40" y="25" font-size="16">p = {p}: {N} members. Across: path below the root (real). Up: state x (p-adic). Colour = depth.</text>'
                f'{dots}</svg>')
    depths = Counter(depth.values())
    print(f"{p} members={N} depths={dict(sorted(depths.items()))} spearman(t,x)={rho:.3f} "
          f"same-branch same-state pairs observed={same_obs} expected={same_exp:.0f}")

if __name__ == "__main__":
    main(int(sys.argv[1]), sys.argv[2])
