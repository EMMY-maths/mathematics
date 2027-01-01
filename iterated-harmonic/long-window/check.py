"""Exact checks for the h_2 window claims.  h_2(n) = sum_{k<=n} 1/(k H_k).
All p-adic work is integer arithmetic modulo a high power of p (no floating point).
Run: python -X utf8 check.py > check-result.txt"""
from fractions import Fraction
from math import log
from sympy import primerange

def vp(x, p):
    v = 0
    while x % p == 0:
        x //= p; v += 1
    return v

def vfrac(q, p):
    return (vp(q.numerator, p) if q else 10**9) - vp(q.denominator, p)

# ---------- part A: one prime p, all n <= N, fixed absolute precision ----------
def padic_run(p, N, OFF=12, PREC=70):
    """Yield (k, vH_k, vT_k, vS_k, p^OFFS * S_k mod p^(OFFS+something)).
    H_k stored as Hs = p^OFF * H_k mod p^PREC (exact to absolute precision p^(PREC-OFF)).
    S_k stored as Ss = p^SOFF * S_k mod p^PREC."""
    M = p ** PREC
    SOFF = 30
    Hs, Ss = 0, 0
    for k in range(1, N + 1):
        a = vp(k, p); ku = k // p ** a
        Hs = (Hs + p ** (OFF - a) * pow(ku, -1, M)) % M
        w = vp(Hs, p) if Hs else None
        assert w is not None and w < PREC - 30, (p, k, "H_k precision exhausted")
        vH = w - OFF
        vkH = a + vH                       # valuation of k H_k
        unit = (ku * (Hs // p ** w)) % M   # unit part of k H_k, known mod p^(PREC-w)
        vT = -vkH
        assert SOFF + vT >= 0
        Ss = (Ss + p ** (SOFF + vT) * pow(unit, -1, M)) % M   # T_k = p^vT / unit
        vS = (vp(Ss, p) - SOFF) if Ss else None
        yield k, vH, vT, vS, Ss, SOFF

def exact_S(N):
    H, S, out = Fraction(0), Fraction(0), []
    for k in range(1, N + 1):
        H += Fraction(1, k); S += 1 / (k * H); out.append((H, S))
    return out

# ---------- part B: each prime p, H_k mod p^K for k < p (p-integral range) ----------
def small_range(p, K=8):
    """Return e[k] = v_p(H_k) (capped at K), r(p), N2(p), v_p(S(p-1))."""
    M = p ** K
    # batch inverses of 1..p-1 mod M
    pref = [1] * p
    for j in range(1, p):
        pref[j] = pref[j - 1] * j % M
    inv_all = pow(pref[p - 1], -1, M)
    inv = [0] * p
    for j in range(p - 1, 0, -1):
        inv[j] = inv_all * pref[j - 1] % M
        inv_all = inv_all * j % M
    H = 0; Hs = [0] * p
    for k in range(1, p):
        H = (H + inv[k]) % M; Hs[k] = H
    e = [0] * p
    for k in range(1, p):
        e[k] = vp(Hs[k], p) if Hs[k] else K
    r = next(k for k in range(1, p) if e[k] >= 1) if any(e[k] >= 1 for k in range(1, p)) else None
    N2 = sum(1 for k in range(1, p - 1) if e[k] >= 2)
    E = max(e[1:])
    assert 2 * E <= K - 1, (p, "precision too low", E)
    # p^E S(p-1) mod p^(K-E): only terms with e_k >= 1 matter modulo p^E
    acc = 0; ME = p ** (K - E)
    for k in range(1, p):
        if e[k] >= 1:
            u = (Hs[k] // p ** e[k]) % ME
            acc = (acc + p ** (E - e[k]) * pow(k * u % ME, -1, ME)) % ME
    vS = -E + (vp(acc, p) if acc % p ** E else E)   # v >= 0 reported as 0 (cannot be negative)
    return e, r, N2, vS, E

def main():
    print("=== B0. cross-check small_range against exact fractions, primes 3..199 ===")
    ex = exact_S(200)
    for p in primerange(5, 200):
        e, r, N2, vS, E = small_range(p)
        H, S = ex[p - 2]
        assert vfrac(S, p) == vS, p
        for k in range(1, p):
            assert min(vfrac(ex[k - 1][0], p), 8) == e[k]
        assert r == min(k for k in range(1, 201) if vfrac(ex[k - 1][0], p) > 0)
    print("ok: v_p(H_k), r(p), v_p(h_2(p-1)) agree with exact Fractions for all primes 5 <= p < 200")

    print("\n=== A0. cross-check padic_run against exact fractions, n <= 200 ===")
    for p in (5, 7, 11, 13):
        for (k, vH, vT, vS, Ss, SOFF), (H, S) in zip(padic_run(p, 200), ex):
            assert vH == vfrac(H, p) and vS == vfrac(S, p), (p, k)
    print("ok: padic_run valuations of H_k and h_2(k) agree with exact Fractions for p in 5,7,11,13, k <= 200")

    print("\n=== A1. Claim (1): window [p-1, p r(p)) for primes 5 <= p <= 60, n <= 20000 ===")
    print(" p  r(p)  v_p(h2(p-1))  window_end  checked_to  result | first n>=p-1 where v_p changes | broken: min v_p(T_k), k in [p, p r(p)+p)")
    N = 20000
    for p in primerange(5, 61):
        e, r, N2, vS0, E = small_range(p)
        end = p * r - 1                       # last n of the claimed window
        lim = min(end, N)
        bad = []; first_change = None; minT_broken = None; where_broken = None
        for k, vH, vT, vS, Ss, SOFF in padic_run(p, min(N, p * r + p)):
            if k == p - 1:
                assert vS == vS0
            if p - 1 <= k <= lim and vS != vS0:
                bad.append(k)
            if k >= p and k <= end and vT < 0:
                bad.append(("term", k))
            if k >= p - 1 and vS != vS0 and first_change is None:
                first_change = k
            if p <= k < p * r + p and (minT_broken is None or vT < minT_broken):
                minT_broken, where_broken = vT, k
        # continue search for a valuation change beyond, up to N
        if first_change is None:
            for k, vH, vT, vS, Ss, SOFF in padic_run(p, N):
                if k >= p - 1 and vS != vS0:
                    first_change = k; break
        print(f"{p:3d} {r:5d} {vS0:6d} {end:12d} {lim:10d}  {'PASS' if not bad else 'FAIL ' + str(bad[:3])}"
              f" | {first_change} | {minT_broken} at k={where_broken}")

    print("\n=== B1. r(p) for all primes 3 <= p <= 20000 vs log p; goodness; N2 ===")
    rows = []
    for p in primerange(5, 20001):
        e, r, N2, vS, E = small_range(p)
        rows.append((p, r, N2, vS, E))
    rat = sorted(rows, key=lambda t: t[1] / log(t[0]))
    print("10 smallest r(p)/log p:", [(p, r, round(r / log(p), 3)) for p, r, *_ in rat[:10]])
    print("min r(p) over p > 1000:", min((r, p) for p, r, *_ in rows if p > 1000))
    print("primes with r(p) <= 10:", [(p, r) for p, r, *_ in rows if r <= 10][:40])
    # rigorous inequality log p <= log lcm(1..r) + log(1 + log r) must hold
    from sympy import primerange as pr
    def loglcm(m):
        return sum(log(q) * int(log(m) / log(q) + 1e-12) for q in pr(2, m + 1))
    viol = [(p, r) for p, r, *_ in rows if log(p) > loglcm(r) + log(1 + log(r)) + 1e-9]
    print("violations of log p <= psi(r) + log(1+log r):", viol)
    badp = [p for p, r, N2, vS, E in rows if vS >= 0]
    print("primes 5..20000 with v_p(h2(p-1)) >= 0 (bad):", badp)
    print("primes with N2(p) > 0:", [(p, N2) for p, r, N2, *_ in rows if N2])
    print("primes with E_p >= 3 (Wolstenholme-type):", [(p, E) for p, r, N2, vS, E in rows if E >= 3])

    print("\n=== B2. Claim (3) counts for x up to 20000 ===")
    import bisect
    from sympy import primepi
    ps = [t[0] for t in rows]
    cumN2 = 0; cumG = 2   # p = 2? no: good primes counted from p = 3; p = 3 checked below
    # p = 3: h_2(2) = 4/3, v_3 = -1, good
    assert vfrac(exact_S(2)[1][1], 3) == -1
    cumG = 1
    j = 0
    print("   x    pi(x)  sumN2  G(x)  (1+d)x/log^2x(d=0)")
    for x in (100, 1000, 5000, 10000, 20000):
        while j < len(rows) and rows[j][0] <= x:
            cumN2 += rows[j][2]; cumG += rows[j][3] < 0; j += 1
        print(f"{x:6d} {int(primepi(x)):6d} {cumN2:5d} {cumG:6d} {x / log(x) ** 2:10.1f}")

    print("\n=== B3. coverage by windows of good primes <= 20000 ===")
    good = [(3, 2)] + [(p, r) for p, r, N2, vS, E in rows if vS < 0]   # r(3) = 2 since H_2 = 3/2
    # windows [p-1, p r(p)); find least n >= 2 not covered
    wins = sorted((p - 1, p * r) for p, r in good)
    reach = 2
    for lo, hi in wins:
        if lo > reach: break
        reach = max(reach, hi)
    print(f"every 2 <= n < {reach} lies in [p-1, p r(p)) for some good prime p <= 20000 (computed)")

    print("\n=== C. Claim (4): 25 h2(n) mod 5 = 3 L(n), and the mod 25 refinement, 4 <= n <= 20000 ===")
    fail4 = []; fail25 = []; failbroken = 0; tested = 0
    for k, vH, vT, vS, Ss, SOFF in padic_run(5, 20000):
        if k < 4: continue
        tested += 1
        L = sum(1 for a in range(10) if 4 * 5 ** a <= k)
        Mn = sum(1 for a in range(10) if 24 * 5 ** a <= k)
        if Ss % 5 ** (SOFF - 2):           # v_5(S) < -2: 25 S not 5-integral
            fail4.append(k); continue
        t = Ss // 5 ** (SOFF - 2)          # 25 S(k), a 5-adic integer, exact mod 5^(PREC-SOFF+2)
        if t % 5 != (3 * L) % 5: fail4.append(k)
        if t % 25 != (3 + 13 * (L - 1) + 15 * Mn) % 25: fail25.append(k)
        if t % 5 != (3 * (L + 1)) % 5: failbroken += 1    # deliberately broken law 3(L+1)
    print(f"tested n = 4..20000 ({tested} values). mod 5 law failures: {fail4[:10]}; mod 25 refinement failures: {fail25[:10]}")
    print(f"broken variant 25 h2(n) = 3(L(n)+1) mod 5 fails at {failbroken} of {tested} n (should be all)")

if __name__ == "__main__":
    main()

def explicit_N():
    """Section D: explicit N(delta) for Theorem 3E. Floats in log space; an estimate of where an
    inequality between smooth functions starts to hold, checked on a grid, not a proof."""
    from math import exp
    c = 1.03883                                  # Rosser-Schoenfeld: psi(x) < 1.03883 x for x > 0
    def logy(L):                                 # log of y solving y (log y - log(1 + log y)) = c n, n = e^L
        t = L                                    # fixed point in log space: log y = L + log c - log(log y - log(1+log y))
        for _ in range(200):
            t = L + log(c) - log(t - log(1 + t))
        return t
    def R(L):                                    # Dusart bound for pi(y) divided by c n / (log n)^2
        t = logy(L)
        return exp(t - L) / t * (1 + 1.2762 / t) * L ** 2 / c
    print("\n=== D. explicit threshold for Theorem 3E (grid in L = log n) ===")
    grid = [x / 10 for x in range(30, 200001)]   # L from 3 to 20000
    vals = [R(L) for L in grid]
    dec = all(vals[i + 1] <= vals[i] + 1e-15 for i in range(len(vals) - 1) if grid[i] >= 20)
    print("R(L) nonincreasing on grid for L >= 20:", dec, "; R at L=20,50,100,1000,10000:",
          [round(R(L), 4) for L in (20, 50, 100, 1000, 10000)])
    for d in (1.0, 0.5, 0.2, 0.1, 0.05):
        Ls = [L for L, v in zip(grid, vals) if v >= 1 + d]
        print(f"delta={d}: R(L) < 1+delta for all grid L > {max(Ls) if Ls else 3.0} (n > e^that)")

if __name__ == "__main__":
    explicit_N()
