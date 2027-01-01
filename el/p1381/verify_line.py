"""Independent exact check of the deepest line with the repo's el.py (read-only import; different code path:
el.Tree builds its own Bernoulli polynomial and recomputes H_n by memoised recursion from the root).
usage: python -I verify_line.py P PREFIX"""
import os, sys, pickle
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
sys.setrecursionlimit(100000)
from el import Tree
p, prefix = int(sys.argv[1]), sys.argv[2]
levels = []
with open(prefix + ".rec", "rb") as f:
    while True:
        try: L = pickle.load(f)
        except EOFError: break
        if not L: break
        levels.append(L)
i, path = 0, []
for d in range(len(levels) - 1, -1, -1):
    a, r, x = levels[d][i]; path.append((r, x)); i = a
path.reverse()
roots = [r for r in range(1, p) if Tree(p, 8).H(r, 1) == 0]
n, line = roots[i], []
for r, x in path:
    n = p * n + r; line.append((n, x))
t = Tree(p, len(line) + 20)
bad = 0
for d, (n, x) in enumerate(line):
    h = t.H(n, 2)
    ok = h % p == 0 and (h // p) % p == x % p
    bad += not ok
print(p, "line members checked", len(line), "mismatches", bad, "last n has", len(str(n)), "decimal digits")
