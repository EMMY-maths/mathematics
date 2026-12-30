"""State-merging test for J_p: do members collapse into few distinct "types"?  python -I merge.py p D
D = expected final depth (levels.py convention: roots n < p are depth 1); the run needs final depth <= D + 1.

What determines a subtree (proof sketch, checked by the asserts below). For a member n put x = H_n / p (p-adic integer).
A child is c = p n + r with H_c = S(c) + x, S(c) = sum of 1/k, k <= c, p not dividing k.
 (a) S(p m + r) mod p^K depends only on m mod p^(K-1): the full blocks change by a sum of 1/k over a complete unit
     system mod p^K when m moves by p^(K-1) (that sum is 0 mod p^K for odd p), and the last block 1/(p m + k) mod p^K
     depends on p m mod p^K.
 (b) So x_c mod p^(K-1) = (x + S(c)) / p mod p^(K-1) is fixed by x mod p^K, n mod p^(K-1) and r.
 (c) Membership of c needs only x mod p (S(pn + r) = H_r mod p, Wolstenholme, p >= 5).
Hence T_k(n) = (x mod p^k, n mod p^(k-1)) fixes the subtree of n down to k generations; each generation uses up one
p-adic digit of x and one digit of n. The full subtree of n (height h) is fixed by T_(h+1)(n). Nothing finite fixes
an infinite subtree: a repeat of T_k along a branch only says the two subtrees agree for k generations.

PASS MARK (written before any run): "collapse" = distinct types / members <= 0.5 at the precision actually required,
sustained over the deeper half of the tree (depth > Dfinal / 2). Tested as: pooled ratio over the deeper half <= 0.5
AND median per-generation ratio <= 0.5. Primary type: T_kreq with kreq = (max subtree height in the generation) + 1,
one precision for the whole generation. Secondary: per-member exact class E = (h, T_(h+1)).
"""
import os, sys, time
from collections import defaultdict
from statistics import median
from math import expm1, log1p
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I drops the script folder; el.py is ours
from el import Tree, J

KS = (1, 2, 3, 5)

def S(t, n, K):  # same sum as Tree.S, powers reduced mod p^K as they go (Tree.S builds (m p)^j exactly: slow)
    p = t.p; M = p ** K
    m, r0 = divmod(n, p)
    assert K + 6 < t.kmax, "raise PREC"
    s = 0
    for e in reversed(range(len(t.F))): s = (s * m + t.F[e]) % M
    pw, q = 1, (-m * p) % M
    for j in range(K + 4):
        s += pw * t.C[j + 1][r0]; pw = pw * q % M
    return s % M

def run(p, D):
    t0 = time.time()
    t = Tree(p, D + 20)
    print(f"# p {p} D {D} kmax {t.kmax} tree init {time.time() - t0:.0f} s", flush=True)
    Hr = [t.C[1][r] % p for r in range(p)]  # H_r mod p
    by_val = defaultdict(list)
    for r in range(p): by_val[Hr[r]].append(r)
    Kd = lambda d: D - d + 7  # precision of H_n stored at depth d (margin 5 for the fixed k up to 5)
    N, X, dep, par, dig = [], [], [], [], []  # member, x = H/p mod p^(Kd-1), depth, parent index, last digit
    for n in range(1, p):
        h = t.C[1][n] % p ** Kd(1)
        if h % p == 0:
            N.append(n); X.append(h // p); dep.append(1); par.append(-1); dig.append(n)
    lo, d = 0, 1
    while lo < len(N):
        hi = len(N)
        print(f"depth {d} members {hi - lo} total {hi} secs {time.time() - t0:.0f}", flush=True)
        Kc = Kd(d + 1)
        assert Kc >= 1, "tree deeper than D + 6: rerun with larger D"
        for i in range(lo, hi):
            n, x = N[i], X[i]
            for r in by_val[(-x) % p]:  # child law: H_c = H_r + x mod p
                c = p * n + r
                v = (S(t, c, Kc) + x) % p ** Kc
                if len(N) < 200: assert v == (t.S(c, Kc) + x) % p ** Kc, "fast S differs"
                assert v % p == 0, "child law failed"
                N.append(c); X.append(v // p); dep.append(d + 1); par.append(i); dig.append(r)
        lo, d = hi, d + 1
    Dfin = d - 1
    print(f"DONE {p} total {len(N)} depth {Dfin} build {time.time() - t0:.0f} s", flush=True)
    assert Dfin <= D + 1, "final depth beyond D + 1: precision margin too small"
    return t, N, X, dep, par, dig, Dfin

def analyse(p, N, X, dep, par, dig, Dfin, D):
    L = len(N)
    kids = [[] for _ in range(L)]
    for i in range(L):
        if par[i] >= 0: kids[par[i]].append(i)
    h = [0] * L
    for i in reversed(range(L)):  # BFS order: children come after parents
        if kids[i]: h[i] = 1 + max(h[c] for c in kids[i])
    prec = lambda i: D - dep[i] + 6  # p-adic digits of x actually held
    intern = {}
    I = lambda key: intern.setdefault(key, len(intern))
    shape = [0] * L  # full subtree, as nested (digit, subtree) sets
    for i in reversed(range(L)): shape[i] = I(("F", tuple(sorted((dig[c], shape[c]) for c in kids[i]))))
    shp = {0: [I(("T",))] * L}  # subtree truncated to k generations
    for k in range(1, max(KS) + 1):
        shp[k] = [I(("T", tuple(sorted((dig[c], shp[k - 1][c]) for c in kids[i])))) for i in range(L)]
    def T(i, k):
        assert k <= prec(i), "precision not held"
        return (k, X[i] % p ** k, N[i] % p ** (k - 1))
    E = [T(i, h[i] + 1) for i in range(L)]
    # Rigour self-checks: equal type => equal subtree (0 violations required).
    for k in KS:
        g = {}
        for i in range(L):
            if prec(i) >= k: assert g.setdefault(T(i, k), shp[k][i]) == shp[k][i], f"T_{k} does not fix {k} generations"
    g = {}
    for i in range(L): assert g.setdefault(E[i], shape[i]) == shape[i], "E does not fix the subtree"
    # Negative control: x mod p^k alone (no digits of n) is NOT enough from k = 2 on (multi.py found this).
    neg = {}
    bad2 = 0
    for i in range(L):
        key = X[i] % p ** 2
        if neg.setdefault(key, shp[2][i]) != shp[2][i]: bad2 += 1
    out = [f"# self-checks passed: T_k fixes k generations (k = {KS}); E = (h, T_(h+1)) fixes the whole subtree",
           f"# negative control: x mod p^2 alone gives {bad2} members whose 2-generation subtree differs from an earlier one with the same key",
           "# depth members shapes shapesNL E E_NL kreq T_kreq klv T_klv T1 T2 T3 T5   (NL = non-leaf only; T_k = distinct (x mod p^k, n mod p^(k-1)))"]
    levels = defaultdict(list)
    for i in range(L): levels[dep[i]].append(i)
    rows = []
    for d in sorted(levels):
        ids = levels[d]; nl = [i for i in ids if kids[i]]
        kreq = max(h[i] for i in ids) + 1; klv = Dfin - d + 1
        row = dict(d=d, n=len(ids), nl=len(nl), sh=len({shape[i] for i in ids}), shnl=len({shape[i] for i in nl}),
                   E=len({E[i] for i in ids}), Enl=len({E[i] for i in nl}), kreq=kreq,
                   Treq=len({T(i, kreq) for i in ids}), klv=klv, Tlv=len({T(i, klv) for i in ids}))
        for k in KS: row[k] = len({T(i, k) for i in ids}) if all(prec(i) >= k for i in ids) else -1
        rows.append(row)
        out.append(f"{d} {row['n']} {row['sh']} {row['shnl']} {row['E']} {row['Enl']} {kreq} {row['Treq']} {klv} {row['Tlv']} "
                   + " ".join(str(row[k]) for k in KS))
    deep = [r for r in rows if r["d"] > Dfin / 2]
    out.append(f"# deeper half: depths {deep[0]['d']}..{Dfin}, {sum(r['n'] for r in deep)} members of {L}")
    verdict = {}
    for key, name in (("Treq", "T_kreq (primary)"), ("E", "E per member (secondary)"), ("sh", "distinct subtree shapes (floor)"),
                      ("Tlv", "T_klv (levels.py lookahead)")) + tuple((k, f"T_{k} fixed") for k in KS):
        pooled = sum(r[key] for r in deep) / sum(r["n"] for r in deep)
        med = median(r[key] / r["n"] for r in deep)
        verdict[key] = pooled <= 0.5 and med <= 0.5
        V = p ** (2 * key - 1) if isinstance(key, int) else 0  # chance baseline: n uniform draws from p^(2k-1) values
        base = f", chance {sum(-V * expm1(r['n'] * log1p(-1 / V)) for r in deep) / sum(r['n'] for r in deep):.3f}" if V else ""
        out.append(f"# ratio {name}: pooled {pooled:.3f} median {med:.3f}{base} -> {'COLLAPSE' if verdict[key] else 'no collapse'}")
    for key in ("shnl", "Enl"):
        out.append(f"# non-leaf only, {key}: pooled {sum(r[key] for r in deep) / max(1, sum(r['nl'] for r in deep)):.3f} "
                   f"({sum(r['nl'] for r in deep)} non-leaf members in the deeper half)")
    # Cross-depth recurrence and ancestor-descendant repeats ("loops").
    for k in KS:
        seen = defaultdict(set)
        for i in range(L):
            if prec(i) >= k: seen[T(i, k)].add(dep[i])
        multi = sum(1 for s in seen.values() if len(s) > 1)
        loops, far = 0, 0
        for i in range(L):
            if prec(i) < k: continue
            a, ti, g = par[i], T(i, k), 1
            while a >= 0:
                if T(a, k) == ti: loops += 1; far = max(far, g)
                a, g = par[a], g + 1
        out.append(f"# T_{k}: {len(seen)} distinct types, {multi} occur at 2+ depths; ancestor-descendant repeats {loops} (max gap {far})")
    seenE = defaultdict(set)
    for i in range(L): seenE[E[i]].add(dep[i])
    out.append(f"# E: {len(seenE)} classes, {sum(1 for s in seenE.values() if len(s) > 1)} occur at 2+ depths "
               f"(ancestor-descendant repeats impossible: height drops by >= 1 each generation)")
    out.append(f"# PASS MARK (primary T_kreq): {'COLLAPSE' if verdict['Treq'] else 'NO COLLAPSE'}; secondary E: {'COLLAPSE' if verdict['E'] else 'NO COLLAPSE'}")
    print("\n".join(out), flush=True)

if __name__ == "__main__":
    assert J(7)[0][-1] == 102728  # same tree code as el.py
    p, D = int(sys.argv[1]), int(sys.argv[2])
    analyse(p, *run(p, D)[1:], D)
