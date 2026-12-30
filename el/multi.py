"""Multi-type view of the Eswarathasan-Levine tree.
Type of a member m: h = H_m / p mod p (decides its child count, see state.py). For each parent -> child step this
script asks how much of the parent is needed to know the child's type h':
  key A = (h, r)                         r = the child's new last digit
  key B = (h, h2, r)                     h2 = next p-adic digit of H_m / p
  key C = (h, h2, m mod p, r)            m mod p = the parent's own last digit
and counts keys that lead to more than one h' (0 conflicts = the child's type is a function of that key).
It also reports the longest chain of only-children (the 'singular' case, the only way a critical multi-type
process can survive forever) and the Perron root of the estimated mean matrix between types.
usage: python -I multi.py P1 P2 ...   (finite J_p only)"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I drops the script folder; el.py is ours
from collections import defaultdict
from el import Tree, J

def one(p):
    j = J(p, maxnodes=10 ** 7)[0]
    assert j is not None, "raise maxnodes"
    js = set(j)
    depth = len(str(max(j))) * 4 // max(1, len(str(p)) - 1)  # shortcut: generous bound on tree depth in base p
    t = Tree(p, 2 * depth + 20)
    K = 3
    hv = {m: t.H(m, K) // p for m in j}  # H_m / p mod p^(K-1)
    keys = {"A": defaultdict(set), "B": defaultdict(set), "C": defaultdict(set)}
    M = [[0.0] * p for _ in range(p)]; npar = [0] * p
    kids = {m: [p * m + r for r in range(p) if p * m + r in js] for m in j}
    for m in j:
        h, h2 = hv[m] % p, hv[m] // p % p
        npar[h] += 1
        for c in kids[m]:
            r, hc = c % p, hv[c] % p
            keys["A"][(h, r)].add(hc); keys["B"][(h, h2, r)].add(hc); keys["C"][(h, h2, m % p, r)].add(hc)
            M[h][hc] += 1
    # check of the step formula in NOTES.md: h' = h2 + (H_r + h)/p - (m mod p) * H2_r  (mod p), p >= 5
    p2 = p * p
    Hr2 = [0] * p; H2r = [0] * p
    for r in range(1, p):
        Hr2[r] = (Hr2[r - 1] + pow(r, -1, p2)) % p2; H2r[r] = (H2r[r - 1] + pow(r * r, -1, p)) % p
    bad = 0
    for m in j:
        h, h2 = hv[m] % p, hv[m] // p % p
        for c in kids[m]:
            r = c % p
            top = (Hr2[r] + h) % p2
            assert top % p == 0, "child law broken"
            bad += (h2 + top // p - (m % p) * H2r[r] - hv[c]) % p != 0
    conf = {k: sum(len(v) > 1 for v in d.values()) for k, d in keys.items()}
    used = {k: len(d) for k, d in keys.items()}
    seen = [a for a in range(p) if npar[a]]
    Mm = [[M[a][b] / npar[a] for b in seen] for a in seen]
    v = [1.0] * len(seen)  # power iteration: Perron root of a nonnegative matrix (row-vector form, v <- v M)
    for _ in range(3000):
        w = [sum(v[a] * Mm[a][b] for a in range(len(seen))) for b in range(len(seen))]
        s1 = sum(w)
        if s1 == 0:  # every line dies out within a few steps: Perron root 0
            rho = 0.0; break
        rho = s1 / sum(v); v = [x / s1 for x in w]
    def chain(m):  # longest run of only-children starting at m
        n = 0
        while len(kids[m]) == 1:
            m = kids[m][0]; n += 1
        return n
    longest = max(chain(m) for m in j)
    only = sum(len(kids[m]) == 1 for m in j)
    return (f"{p} |J|={len(j)} types_seen={len(seen)} perron={rho:.3f} only_child_nodes={only} longest_only_chain={longest} formula_misses={bad} "
            + " ".join(f"key{k}: {conf[k]}/{used[k]} conflicting" for k in "ABC"))

if __name__ == "__main__":
    for a in sys.argv[1:]:
        print(one(int(a)), flush=True)
