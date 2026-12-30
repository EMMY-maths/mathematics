"""Mixing test for the Eswarathasan-Levine tree: does a member's number of children depend on its parent's?
Boyd's model treats every member's state h = H_m / p mod p as a fresh uniform draw, so the children of a node with
k children should have the same mean child count whatever k is. Prints, per parent child count k, how many
children such parents have in total and their mean own child count, plus the overall mean over non-root members.
usage: python -I mix.py P1 P2 ...   (finite J_p only)"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I drops the script folder; el.py is ours
from collections import defaultdict
from el import J

def one(p):
    j = J(p, maxnodes=10 ** 7)[0]
    assert j is not None, "raise maxnodes"
    js = set(j)
    kids = {m: [p * m + r for r in range(p) if p * m + r in js] for m in j}
    by = defaultdict(list)  # parent's child count -> own child counts of those children
    for m in j:
        for c in kids[m]:
            by[len(kids[m])].append(len(kids[c]))
    allc = [x for v in by.values() for x in v]
    rows = " ".join(f"k={k}:n={len(v)},mean={sum(v)/len(v):.2f}" for k, v in sorted(by.items()))
    return f"{p} |J|={len(j)} nonroot={len(allc)} mean={sum(allc)/len(allc):.3f} {rows}"

if __name__ == "__main__":
    for a in sys.argv[1:]:
        print(one(int(a)), flush=True)
