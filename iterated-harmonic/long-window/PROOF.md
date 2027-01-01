# Checking four claims about h_2(n) = sum_{k=1}^n 1/(k H_k)

Notation. H_k = 1 + 1/2 + ... + 1/k. T_k = 1/(k H_k). S(n) = h_2(n) = T_1 + ... + T_n.
v_p is the p-adic valuation on nonzero rationals (v_p(0) = +infinity). A prime p is *good* if v_p(S(p-1)) < 0.
J_p = {m >= 1 : v_p(H_m) > 0}, and r(p) = min J_p.
Conjecture (Ash, Ash, Ash, Plaza, arXiv:2303.02832): S(n) is not an integer for n >= 2.
Known (public, with a Lean proof): if p is good, S(n) is not an integer for p-1 <= n <= 2p-1.

Status words: **proved** (written proof below, every step checked by hand), **computed** (exact integer
arithmetic in check.py), **gap** (a step not done). Claim 1 is also checked by Lean (../../lean/H2Window.lean); the rest is not.

## Lemma 0 (block decomposition)

For a prime p and k >= 1, write m = floor(k/p). Then H_k = H_m / p + U_k, where U_k is the sum of 1/j over
1 <= j <= k with p not dividing j. U_k is p-integral (each term is). H_0 = 0.

*Proof.* The multiples of p up to k are p, 2p, ..., mp, and sum_{i<=m} 1/(ip) = H_m/p. QED.

Lemma 0' (r(p) exists and r(p) <= p-1 for odd p). For p >= 5, Wolstenholme's theorem gives v_p(H_{p-1}) >= 2.
For p = 3, H_2 = 3/2. So p-1 is in J_p and r(p) <= p-1. Also, for 1 <= m <= p-1 the denominator of H_m has no
factor p, so v_p(H_m) >= 0, and for 1 <= m < r(p) we get v_p(H_m) = 0 exactly.

## Claim (1): the long window. **Proved.**

Statement. Let p be an odd prime with v_p(S(p-1)) < 0. Then v_p(S(n)) = v_p(S(p-1)) for every n with
p-1 <= n <= p r(p) - 1. In particular S(n) is not an integer there.
(Astra states exactly this, as "p-1 <= n < p r(p)". No hypothesis beyond "p odd and good" is needed.)

Proof.
1. It suffices to show v_p(T_k) >= 0 for p <= k <= p r(p) - 1: adding p-integral numbers to a number of
   negative valuation does not change its valuation.
2. Fix such k and let m = floor(k/p). Then 1 <= m <= r(p) - 1 <= p - 2.
3. By Lemma 0', v_p(H_m) = 0, so v_p(H_m/p) = -1. By Lemma 0, H_k = H_m/p + U_k with v_p(U_k) >= 0,
   so v_p(H_k) = -1 (strict triangle inequality).
4. k <= p r(p) - 1 < p^2, so v_p(k) <= 1.
5. v_p(T_k) = -v_p(k) - v_p(H_k) = 1 - v_p(k) >= 0. QED.

Remarks.
* The window cannot be pushed past p r(p) - 1 by this argument: at k = p r(p), m = r(p), v_p(H_m/p) >= 0,
  so v_p(H_k) >= 0 and v_p(T_k) = -1 - v_p(H_k) <= -1. The term at k = p r(p) always has a pole. Whether the
  valuation of S actually changes there depends on cancellation; computed: for p = 5 it first changes at
  n = 2500, for p = 11 at n = 848, and for the other primes 7..59 not at all up to 20000.
* For p = 5, 13, 17, ... with r(p) = p - 1 the public 5-adic / p-adic law (see claim 4) already gives much more.

## Claim (2): r(p) >= (1 - o(1)) log p. **Proved** (with an explicit constant as well).

Statement. Let D_m = lcm(1, ..., m) and psi(m) = log D_m. For every odd prime p, with r = r(p):
  log p <= psi(r) + log(1 + log r).
Consequently (a) r(p) >= (log p - log(1 + log p)) / 1.03883 for all odd p, and (b) r(p) >= (1 - o(1)) log p.

Proof.
1. Write H_r = A/B in lowest terms. B divides D_r, so D_r H_r = A (D_r/B) is a positive integer multiple of
   A. Hence A <= D_r H_r.
2. H_r <= 1 + log r (compare the sum with the integral of 1/t).
3. v_p(H_r) > 0 means p divides A, so p <= A <= D_r (1 + log r). Take logs.
4. (a): Rosser and Schoenfeld (1962, Theorem 12) give psi(x) < 1.03883 x for all x > 0 (cited, not re-proved).
   Also r <= p - 1 < p. So log p < 1.03883 r + log(1 + log p).
5. (b): (a) shows r(p) -> infinity. The prime number theorem gives psi(r) = (1 + o(1)) r as r -> infinity.
   So log p <= (1 + o(1)) r + log(1 + log r), and log(1 + log r) = o(r). QED.

The bound is far from the truth on average (heuristically r(p) is often of size comparable to p) and near-equality occurs
(asymptotic sharpness is not claimed and is open): computed, r(137) = 5 (ratio r/log p = 1.016) and r(7129) = 9 (ratio 1.014).

## Claim (3): a density of good primes suffices. **Proved**, with the covering made explicit.

Let G(x) = #{good primes p <= x}. Let c = 1.03883 and g(t) = (log t - log(1 + log t))/c, so r(p) >= g(p)
by claim 2(a). The function t g(t) (positive for t > 1) is continuous and strictly increasing for t >= 3 (derivative of
log t - log(1 + log t) is (log t)/(t (1 + log t)) > 0, and the value at 3 is positive). For n >= 2 let y(n) be
the unique y >= 3 with y g(y) = n (this exists since 3 g(3) is about 1.03 < 2).

**Theorem 3E (unconditional implication).** If n >= 2 and G(n) > pi(y(n)), then S(n) is not an integer.

Proof. G(n) > pi(y(n)) means some good prime p satisfies y(n) < p <= n. The prime 2 is not good (S(1) = 1), so p is odd. Then p - 1 <= n, and
p r(p) >= p g(p) > y(n) g(y(n)) >= n (strict monotonicity of t g(t)), so n <= p r(p) - 1. By claim 1,
v_p(S(n)) < 0. QED.

**Corollary 3A (Astra's asymptotic form).** Suppose there are delta > 0 and x0 with
G(x) >= (1 + delta) x/(log x)^2 for all x >= x0. Then there is N0 = N0(delta, x0) with S(n) not an integer for
all n >= N0.

Proof. Put eps = min(delta, 1)/4 (so (1 + eps)^2 < 1 + delta; this repairs eps = delta/4, which fails for delta >= 8).
1. By the prime number theorem, psi(m) <= (1 + eps) m for m >= m0(eps). By claim 2(a), r(p) >= m0 once
   p >= p1(eps). For such p, the argument of claim 2 gives r(p) >= g_eps(p) := (log p - log(1 + log p))/(1 + eps).
2. Let y_eps(n) solve y g_eps(y) = n. Then log y_eps(n) = log n - log log n + O(1) and
   y_eps(n) = (1 + eps)(1 + o(1)) n / log n.
3. By the prime number theorem pi(y) <= (1 + eps) y / log y for y >= y0(eps). So
   pi(y_eps(n)) <= (1 + eps)^2 (1 + o(1)) n/(log n)^2 < (1 + delta) n/(log n)^2 <= G(n)
   for n >= N0, where N0 is chosen so that n >= x0, y_eps(n) >= max(p1, y0), and the o(1) term is below
   the margin (1 + delta)/(1 + eps)^2 - 1 > 0.
4. The proof of Theorem 3E with g_eps in place of g gives a good p in (y_eps(n), n] with n <= p r(p) - 1. QED.

Dependence on delta, explicitly. With the fixed constant c = 1.03883 instead of 1 + eps, and Dusart's bound
pi(y) <= (y/log y)(1 + 1.2762/log y) for y > 1 (cited, not re-proved), Theorem 3E shows: if
G(x) >= (1 + delta) c x/(log x)^2 for all x >= x0, then S(n) is not an integer for all n >= max(x0, N(delta)),
where N(delta) is where R(n) := Dusart(y(n)) / (c n/(log n)^2) falls below 1 + delta. Computed on a grid in
log n (floating point, an estimate, not a proof): R(n) < 1 + delta at every grid point (step 0.1 in log n, 3 <= log n <= 20000) beyond
  delta = 1: log N = 13.8;  0.5: 29.3;  0.2: 81.2;  0.1: 178.7;  0.05: 395.9
(the last failing grid point plus one step; monotonicity of R is observed on the grid, not proved).
**Gap:** these thresholds are floating-point estimates, and the version with constant 1 (Corollary 3A) has
an effective but uncomputed N0, since I did not plug in explicit PNT error terms.

Finite check left. All 2 <= n < max(x0, N(delta)). Two existing inputs:
* computed here: every 2 <= n < 399,860,012 lies in a window [p-1, p r(p)) of a good prime p <= 20000
  (H_k computed mod p^8; with E = max v_p(H_k) <= 3 the program computes p^E S(p-1) mod p^(8-E) and asserts
  2E <= 7, so the leading residue is exact; cross-checked against exact fractions for p < 200);
* public Lean result (sashwathsk2588/conjecture-proofs, HeadlineBig.lean): S(n) is not an integer for
  2 <= n < 4 * 5^2154 (about e^3468). This exceeds every N(delta) above, so for delta >= 0.05 only x0 matters.
Whether x0 is small is part of the (unproved) hypothesis.

**Sufficient condition via double zeros. Proved.** Let N2(p) = #{1 <= k <= p-2 : p^2 divides the numerator of H_k}.
If p >= 5 and N2(p) = 0, then p is good: by Wolstenholme v_p(H_{p-1}) = E >= 2, every other k < p-1 has
v_p(H_k) <= 1 < E, so the term T_{p-1} is the unique term of S(p-1) with valuation -E and v_p(S(p-1)) = -E.
So G(x) >= pi(x) - 1 - sum_{5<=p<=x} N2(p) (p = 2 is not counted; p = 3 is good since S(2) = 4/3). If
sum_{p<=x} N2(p) <= (1 - delta) pi(x) for x >= x0, then G(x) >= delta pi(x) - 1, which exceeds
(1 + delta') c x/(log x)^2 for large x; Corollary 3A applies. Computed for x <= 20000: the sum is 3
(p = 11, 43, 1153, one k each) against pi(20000) = 2262, and G(20000) = 2261 (every odd prime <= 20000 is good).

Caution. The hypothesis of Corollary 3A is not known and may be as hard as the conjecture; Astra says the same.
The corollary only lowers the target from "every prime is good" to "many primes are good".

## Claim (4): 25 S(n) = 3 L(n) (mod 5) for n >= 4, L(n) = #{a >= 0 : 4*5^a <= n}. **Proved. Known.**

Proof.
1. J_5 = {4, 20, 24}. First block: H_1 = 1, H_2 = 3/2, H_3 = 11/6, H_4 = 25/12; only m = 4 has v_5 > 0.
   For k = 5m + s with m >= 1, Lemma 0 gives v_5(H_k) = v_5(H_m) - 1 < 0 unless m is in J_5. So every element
   of J_5 above 4 descends from a smaller element.
2. Complete block: sum_{j=1}^4 1/(5t + j) = H_4 - 5t H_4^(2) (mod 25), and H_4^(2) = 1 + 1/4 + 1/9 + 1/16 is
   1 + 4 + 4 + 1 = 10 = 0 mod 5, while 25 | H_4. So each block of four non-multiples sums to 0 mod 25.
3. Children of 4: H_{20+s} = H_4/5 + U, U = (four complete blocks) + (1/21 + ... + 1/(20+s)), so
   H_{20+s} = 5/12 + H_s (mod 5) for s <= 3 (nonzero for s = 1, 2, 3 as H_s = 1, 4, 1 mod 5), and
   H_20 = H_24 = 5/12 (mod 25), so v_5(H_20) = v_5(H_24) = 1.
4. Children of 20 and 24 (m in {20, 24}): H_m/5 = 1/12 = 3 (mod 5), and U = H_s (mod 5); 3 + H_s for
   s = 0..4 is 3, 4, 2, 4, 3, never 0. So J_5 = {4, 20, 24}.
5. For any m >= 1, (5m) H_{5m} = m H_m + 5m U_{5m}, and U_{5m} is m complete blocks, so v_5(5m U_{5m}) >= 3.
   Iterating, k H_k = u H_u (mod 125 Z_5) for k = 5^a u, 5 not dividing u.
6. For u coprime to 5: v_5(u H_u) = v_5(H_u), which is 2 for u = 4, 1 for u = 24, and <= 0 otherwise
   (note 20 is not coprime to 5). Since v_5(u H_u) <= 2 < 3, the congruence mod 125 transfers this valuation
   to k H_k. So v_5(T_k) = -2 exactly for k = 4*5^a, v_5(T_k) = -1 for k = 24*5^a,
   and v_5(T_k) >= 0 otherwise.
7. For k = 4*5^a: k H_k / 25 = 4 H_4 / 25 = 1/3 (mod 5), so 25 T_k = 3 (mod 5). All other terms have
   25 T_k = 0 (mod 5). Summing gives 25 S(n) = 3 L(n) (mod 5). QED.

Consequence: v_5(S(n)) = -2 whenever 5 does not divide L(n), i.e. for 4*5^a <= n < 4*5^(a+1) with
a not = 4 (mod 5).

Comparison with the public 5-adic law (sashwathsk2588/conjecture-proofs, PadicLaw.lean with Cert5.lean, in Lean):
S(n) - lawMain(5, n) is 5-integral, with residues 3, 13, 15 over 25 for the terms at 4, 20*5^a, 24*5^a. That is
25 S(n) = 3 + 13 cnt(20, n) + 15 cnt(24, n) (mod 25), which is exactly Astra's "mod 25 refinement" (that refinement is cited and computed here, not re-proved)
(cnt(20, n) = L(n) - 1, cnt(24, n) = M(n)), and Astra's mod 5 statement is its reduction mod 5. So claim 4 is
correct and **not new**; the public repository also proves non-integrality for all 2 <= n < 4 * 5^2154.
Computed: both the mod 5 and the mod 25 forms hold for every 4 <= n <= 20000.

## Other statements in the same answer (checked only in passing)

* Prop. 1 (window to 2p - 1): proved, as the special case of claim 1: r(p) >= 2 for every p because
  H_1 = 1, so 2p - 1 <= p r(p) - 1.
* "v_p(H_k) <= 0 alone would not suffice when p | k": correct remark; at k = p one needs v_p(H_p) = -1.
* Density > 1/2 suffices for the 2p window; positive lower relative density suffices for claim 1's window:
  both follow from the PNT in the same way as Corollary 3A. Not written out.
* Reflection congruences (Section 3 of the answer) and the p = 11 example: not checked here.

## Second opinion

An independent model (not OpenAI) refereed this write-up; its report is referee-report.txt. It found
no error in claims 1, 2, 3E or 4, and the fixes above (eps choice for delta >= 8, table rounding, wording on
sharpness, small stated gaps) come from it. It notes that J_5 = {4, 20, 24} and the descent are classical
(Eswarathasan-Levine 1991, Boyd 1994).

## Gaps and limits

* Rosser-Schoenfeld and Dusart constants are cited, not re-proved.
* N(delta) values are floating-point estimates on a grid.
* N0 in Corollary 3A is effective but not computed.
* The hypothesis on G(x) is open; nothing here proves the conjecture.
