"""Fast level-by-level Eswarathasan-Levine tree with falling p-adic precision.
Member n, state x_n = H_n / p in Z_p. Child c = p n + r:  H_c = S(c) + x_n,  S(c) = F(n) + L(n, r),
F(n) = sum of 1/k over full blocks k < p n (p not dividing k), a polynomial in n with p-integral coefficients,
L(n, r) = sum_{s=1..r} 1/(n p + s). Mod p, S(c) = H_r (A_1 = 0), so the children are exactly the r with
H_r = -x_n (mod p): no search over all p values. Precision: a member at level d keeps x mod p^(K0 - d);
each generation spends one digit. Everything is exact modular integer arithmetic.
Output per level: one line "L d count" on stdout, and a binary record file of (parent index, r, x mod p^3).
usage: python -I tree.py P DEPTH OUTPREFIX [WORKERS]"""
import sys, os, time, pickle
from math import comb
from multiprocessing import Pool
import sympy

def build_F(p, K):
    """F[e] mod p^K, F(n) = sum_j (-p)^j A_{j+1} P_j(n), P_j(n) = sum_{k<n} k^j by Faulhaber (B_1 = -1/2).
    Terms are scaled by p^c so the p's in denominators (j+1 and B_i) never need inverting."""
    c = 2                          # scale p^c covers v_p(j+1) + v_p(den B_i) for every j used
    while p ** (c - 1) <= K + 2 * c + 4: c += 1
    J = K + c + 2                  # (-p)^j with j >= J is 0 mod p^K even after losing c digits
    W = p ** (K + c)
    inv = [0] + [pow(s, -1, W) for s in range(1, p)]
    A, pw = [0] * (J + 2), inv[:]  # A[i] = sum_s s^-i mod W
    for i in range(1, J + 2):
        A[i] = sum(pw) % W
        pw = [a * b % W for a, b in zip(pw, inv)]
    Bu, Bv = [], []
    for i in range(J + 1):
        b = sympy.Rational(-1, 2) if i == 1 else sympy.bernoulli(i)
        num, den = int(b.p), int(b.q)
        v = 0
        while den % p == 0: den //= p; v += 1
        assert v <= 1
        Bu.append(num * pow(den, -1, W) % W); Bv.append(v)
    T = [0] * (J + 2)
    for j in range(J):
        q, v = j + 1, 0
        while q % p == 0: q //= p; v += 1
        w = pow(-p, j, W) * A[j + 1] * pow(q, -1, W) % W
        for i in range(j + 1):
            if Bu[i] == 0: continue
            e = c - v - Bv[i]
            assert e >= 0
            T[j + 1 - i] = (T[j + 1 - i] + w * comb(j + 1, i) % W * Bu[i] * p ** e) % W
    assert all(t % p ** c == 0 for t in T), "F not p-integral"
    M = p ** K
    F = [(t // p ** c) % M for t in T]
    while F and F[-1] == 0: F.pop()
    return F

G = {}
def init(p, Fmax, fib):
    G.update(p=p, Fmax=Fmax, fib=fib, K=None)

def setk(K):  # per process: F reduced mod p^K, cached until K changes
    if G['K'] != K:
        M = G['p'] ** K
        F = [c % M for c in G['Fmax']]
        while F and F[-1] == 0: F.pop()
        G.update(K=K, M=M, F=F)

def kids(item):
    """item = (index, x mod p^K, n mod p^K). Returns [(index, r, x_child mod p^(K-1), n_child mod p^(K-1))]."""
    idx, x, n, K = item
    setk(K)
    p, F, M, fib = G['p'], G['F'], G['M'], G['fib']
    rs = fib.get((-x) % p)
    if not rs: return []
    f = 0
    for c in reversed(F): f = (f * n + c) % M
    base, rmax = n * p, rs[-1]
    pre = [1] * (rmax + 1)                      # batch inversion of (n p + s), s = 1..rmax
    for s in range(1, rmax + 1): pre[s] = pre[s - 1] * (base + s) % M
    iv = pow(pre[rmax], -1, M)
    invs = [0] * (rmax + 1)
    for s in range(rmax, 0, -1):
        invs[s] = iv * pre[s - 1] % M; iv = iv * (base + s) % M
    out, acc, s0 = [], 0, 0
    M1 = M // p
    for r in rs:
        for s in range(s0 + 1, r + 1): acc += invs[s]
        s0 = r
        h = (f + acc + x) % M
        assert h % p == 0
        out.append((idx, r, (h // p) % M1, (base + r) % M1))
    return out

def run(p, depth, prefix, workers=20, selfcheck=None):
    K0 = depth + 2
    t0 = time.time()
    Hr, s = [0], 0
    for r in range(1, p): s = (s + pow(r, -1, p)) % p; Hr.append(s)
    fib = {}
    for r in range(p): fib.setdefault(Hr[r], []).append(r)
    Fmax = build_F(p, K0)
    print(f"# F built, {len(Fmax)} coefficients, {time.time() - t0:.0f} s", flush=True)
    M0 = p ** K0
    level = []
    for r in range(1, p):
        h = sum(sympy.Rational(1, k) for k in range(1, r + 1))
        num, den = int(h.p), int(h.q)
        if num % p == 0:
            level.append((len(level), num // p * pow(den, -1, M0) % M0, r))
    rec = open(prefix + ".rec", "wb") if prefix else None
    allcounts, K, d = [], K0, 1
    pool = Pool(workers, initializer=init, initargs=(p, Fmax, fib)) if workers > 1 else None
    init(p, Fmax, fib)
    while level and d <= depth:
        allcounts.append(len(level))
        print(f"L {d} {len(level)} {time.time() - t0:.0f}", flush=True)
        items = [(i, x, n, K) for (i, x, n) in level]
        if pool and len(items) >= 4 * workers:
            res = pool.map(kids, items, chunksize=max(1, len(items) // (workers * 4)))
        else:
            res = [kids(it) for it in items]
        nxt = []
        for lst in res:
            for (pi, r, x, n) in lst: nxt.append((pi, r, x, n))
        if rec: pickle.dump([(a, b, c % p ** 3) for (a, b, c, _) in nxt], rec)
        if selfcheck is not None: selfcheck.append([(a, b) for (a, b, _, _) in nxt])
        level = [(i, x, n) for i, (_, _, x, n) in enumerate(nxt)]
        K -= 1; d += 1
    if pool: pool.close()
    done = not level
    print(("DONE" if done else "STOPPED"), p, "total", sum(allcounts), "depth", len(allcounts), flush=True)
    return allcounts, done

def members(p, depth):
    """Rebuild the member integers from the (parent, r) links, for the self-test."""
    links = []
    counts, done = run(p, depth, None, workers=1, selfcheck=links)
    roots = [r for r in range(1, p) if sum(sympy.Rational(1, k) for k in range(1, r + 1)).p % p == 0]
    lv, out = roots, list(roots)
    for L in links:
        lv = [p * lv[a] + b for a, b in L]; out += lv
    return sorted(out), done

if __name__ == "__main__":
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))  # read-only import of the repo's el.py
    from el import J
    for q in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        mine, done = members(q, 60)
        ref = J(q)[0]
        assert done and mine == ref, (q, len(mine), len(ref))
        print("selftest ok", q, len(mine), file=sys.stderr, flush=True)
    if len(sys.argv) > 2:
        p, depth, prefix = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
        w = int(sys.argv[4]) if len(sys.argv) > 4 else 20
        run(p, depth, prefix, w)
