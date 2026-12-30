"""Child-count law and 'state' mixing test for the Eswarathasan-Levine tree.
Mod p, S(pm + r) = m*A_1 + H_r = H_r (Wolstenholme: A_1 = 0 mod p), so child pm + r of member m is a member iff
H_r = -h (mod p), h = H_m / p mod p. The number of children is therefore EXACTLY mult(-h), the number of r in
0..p-1 with H_r = -h mod p. Cap = max mult. Boyd's random model = h uniform, giving mean children exactly 1.
This script checks the law on every member, and measures how far the real h values are from uniform.
usage: python -I state.py P1 P2 ...      (each prime's J_p must be finite and small enough for el.J)"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I drops the script folder; el.py is ours
from collections import Counter
from el import Tree, J

def one(p, kmax=60):
    try:
        return one_k(p, kmax)
    except AssertionError as e:
        if "raise PREC" not in str(e): raise
        return one(p, 2 * kmax)  # deep trees (127 has depth 145) need more p-adic digits

def one_k(p, kmax):
    j = J(p)[0]
    t = Tree(p, kmax)
    Hr = [0] + [t.H(r, 1) for r in range(1, p)]
    mult = Counter(Hr)
    js = set(j)
    kids_obs, kids_law = [], []
    for m in j:
        h = t.H(m, 2) // p
        kids_law.append(mult[(-h) % p])
        kids_obs.append(sum(p * m + r in js for r in range(p)))
    assert kids_obs == kids_law, (p, "law fails")
    mean = sum(kids_law) / len(j)
    return p, len(j), max(mult.values()), max(kids_law), round(mean, 3), Counter(kids_law)

if __name__ == "__main__":
    print("p |J| cap maxkids meankids kids-histogram", flush=True)
    for a in sys.argv[1:]:
        print(*one(int(a)), flush=True)
