"""Level-by-level J_p with progress: python -I levels.py p maxlevel kmax
Prints, per depth, how many members exist at that depth (numbers with that many base-p digits), flushed,
so a long run shows whether the tree is dying out or growing. Restarts with doubled kmax if precision runs out."""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I drops the script folder; el.py is ours
from el import Tree, J

def levels(p, maxlevel, kmax):
    t = Tree(p, kmax)
    level = [n for n in range(1, p) if t.H(n, 1) == 0]
    total, d, t0 = len(level), 1, time.time()
    while level and d <= maxlevel:
        print(f"depth {d} members {len(level)} total {total} secs {time.time() - t0:.0f}", flush=True)
        nxt = [p * m + r for m in level for r in range(p) if t.H(p * m + r, 1) == 0]
        t.memo = {k: v for k, v in t.memo.items() if k[0] >= p ** (d - 1)}  # shortcut: drops shallow cache, fine for BFS
        level, total, d = nxt, total + len(nxt), d + 1
    print("DONE" if not level else "STOPPED", p, "total", total, "depth", d - 1, flush=True)

if __name__ == "__main__":
    assert J(7)[0][-1] == 102728  # same tree code as el.py
    p, maxlevel, kmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    while True:
        try:
            levels(p, maxlevel, kmax); break
        except AssertionError as e:
            if "raise PREC" not in str(e): raise
            kmax *= 2; print("restart kmax", kmax, flush=True)
