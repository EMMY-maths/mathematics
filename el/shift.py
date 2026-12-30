"""Shift test: does a member's state depend only on its RECENT digits?
Exact step: x_c = (x_m + C(m, r)) / p, with x = H/p and C(m, r) = (full blocks below p m) + sum_{k<=r} 1/(p m + k).
If the state h = x_n mod p is fixed by the last L base-p digits of n (n mod p^L), the tree is a shift with
finite memory (like Lagarias's 3x+1 conjugacy) and an infinite branch becomes a p-adic object. If it needs the whole n,
the real side stays in.
For each L: groups of members sharing n mod p^L, how many groups have 2+ members, how many disagree on h.
Control: the same groups with states shuffled (what 'no dependence at all' looks like).
Also prints the last-digit histogram (do 0 and p-1 dominate?).
usage: python -I shift.py P1 P2 ..."""
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I drops the script folder; el.py is ours
from collections import defaultdict, Counter
from el import Tree, J

def conflicts(j, h, p, L):
    g = defaultdict(set); size = Counter()
    for n in j:
        k = n % p ** L
        g[k].add(h[n]); size[k] += 1
    multi = [k for k in size if size[k] > 1]
    return len(multi), sum(len(g[k]) > 1 for k in multi)

def one(p):
    j = [n for n in J(p, maxnodes=10 ** 7)[0] if n >= p]  # skip roots (no digits below them)
    depth = max(len(str(n)) for n in j) * 4  # shortcut: generous digit bound (base 10 length * 4 >= base p length for p >= 2)
    t = Tree(p, depth + 20)
    h = {n: (t.H(n, 2) // p) % p for n in j}
    rnd = random.Random(1); vals = list(h.values()); rnd.shuffle(vals)
    hs = dict(zip(j, vals))
    last = Counter(n % p for n in j)
    print(f"{p} members={len(j)} last digit 0 or p-1: {(last[0] + last[p - 1]) / len(j):.3f}; top digits {last.most_common(5)}")
    for L in range(1, 7):
        g, c = conflicts(j, h, p, L); gs, cs = conflicts(j, hs, p, L)
        print(f"  L={L}: groups with 2+ members={g}, disagreeing={c} (shuffled control: {cs})", flush=True)
        if g == 0:
            break

if __name__ == "__main__":
    for a in sys.argv[1:]:
        one(int(a))
