# Independent re-derivation of the 3/5 almost-all fibre bound (Claude, 28 Dec 2026)

**Theorem (May be new; written proof, AI-checked; counting core in Lean).** Let M_p be the size of the largest
fibre {0 <= r <= p-1 : H_r = c mod p}. For every fixed 0 < eps < 2/5 there is a constant C(eps) such that for all
large P,
  #{P < p <= 2P prime : M_p > P^(3/5 + eps)} <= C(eps) P^(1 - 5 eps).
Summing over the dyadic ranges P = x/2, x/4, ... gives #{p <= x : M_p > p^(3/5 + eps)} = O(x^(1 - 5 eps)), so these
primes have relative density 0. The same Lean count (`final_div`) also gives the slightly sharper form noted at the
end of lean/ThreeFiveFinal.lean: outside a set of primes of relative density 0, M_p << p^(3/5) (log p)^2.
The bound known for every p is M_p << p^(2/3) (Sanna 2016, Lemma 2.2; Wu-Chen 2017).

Written from scratch by an AI model (Claude Opus 5.5 or 5.6; the session record does not say which) without copying an earlier AI draft of the argument (OpenAI GPT-6.3 Astra; unpublished), then compared with it. Notation: for a prime p and a residue c,
S = {0 <= r <= p-1 : H_r = c mod p}; M_p = max over c of |S|. f_d(X) = (X+1)(X+2)...(X+d).

## Step 1. Crowding forces short triples (pure counting; proved in Lean, ThreeFive.lemma5_comb)
Sort S as r_1 < ... < r_M. The M-2 consecutive triples (r_j, r_j+1, r_j+2) have diameters delta_j = r_(j+2) - r_j.
Each gap r_(i+1) - r_i lies in at most two triples, so sum delta_j <= 2(r_M - r_1) <= 2(p-1). Hence fewer than
2p/D triples have delta_j > D, and M - 2 <= 2p/D + (number of triples with delta_j <= D).

## Step 2. A short triple is a common root mod p (proved in Lean, ThreeFive.common_root)
For a narrow triple put a = r_j, d = r_(j+1) - a, e = r_(j+2) - a, so 0 < d < e <= D and a + e <= p - 1. Then
a+1, ..., a+e are nonzero mod p and H_(a+d) - H_a = sum_(i<=d) 1/(a+i) = f_d'(a)/f_d(a). Both differences vanish,
so f_d'(a) = f_e'(a) = 0 mod p. Distinct triples have distinct a. So
M_p <= 2 + 2p/D + T_p(D), with T_p(D) = sum over 1 <= d < e <= D of #{a mod p : f_d'(a) = f_e'(a) = 0}.

## Step 3. Each pair gives a nonzero integer (Lemma 1; proved in Lean over Q, ThreeFive.lemma1)
f_d' and f_e' are coprime over Q, so R_(d,e) = Res(f_d', f_e') is a nonzero integer.
Sketch (the route the Lean proof takes, `real_core`): f_d has the d simple real roots -1, ..., -d, so by Rolle f_d'
has d-1 real roots, one strictly between each pair of neighbours; these are all its roots, and each lies in (-d, -1).
At such a root t, sum_{i<=d} 1/(t+i) = f_d'(t)/f_d(t) = 0, and t + i > 0 for every i > d. So
f_e'(t)/f_e(t) = 0 + sum_{d<i<=e} 1/(t+i) > 0, and f_e'(t) is not 0. Hence there is no common root.

## Step 4. Common roots cost valuation (Lemma 2; proved in Lean, ThreeFive.lemma2_dvd and lemma2)
For p > D the leading coefficient d of f_d' is a unit mod p, so the Sylvester matrix reduces to that of the reduced
polynomials. t distinct common roots mod p give a common factor of degree >= t, so the reduced Sylvester matrix has
corank >= t; over Z_(p) that means at least t invariant factors divisible by p, so p^t | R_(d,e).
This is standard: the corank over F_p equals the number of Smith invariant factors divisible by p.

## Step 5. Heights and Markov
Hadamard (the Lean proof uses the cruder bound det <= n! max^n, `Matrix.det_le`; the total is still << D^4 log D):
log|R_(d,e)| << d e log D, so sum over pairs << D^4 log D. Summing v_p over primes:
sum over P < p <= 2P of T_p(D) log p <= sum over pairs of log|R_(d,e)|, so sum_p T_p(D) << D^4 (using D < P).
Take D = 8 P^(2/5 - eps). Then 2p/D <= P^(3/5+eps)/2, so M_p > P^(3/5+eps) forces T_p(D) >= P^(3/5+eps)/3 for large P.
Number of such p in (P, 2P] << D^4 / P^(3/5+eps) << P^(1 - 5 eps), against about P / log P primes there.

## Verdict
This derivation agrees at every step with the earlier AI draft and an AI review of it; neither is published here, so that comparison cannot be checked from this repository. Exponent bookkeeping checked:
8/5 - 4eps - 3/5 - eps = 1 - 5eps. Heuristically the method stops at 3/5 (it needs D^4 / P^theta = o(P) with D ~ P^(1-theta), where theta is the fibre exponent); this is not proved.
Remaining risk: (a) Steps 1-5 are machine-checked in non-asymptotic form (lean/ThreeFiveFinal.lean, final_count_D4); the eps-statement and dyadic sum are written proofs, not machine-checked;
(b) novelty: not found in zbMATH or Google Scholar citing lists of Wu-Chen 2017 and Sanna 2016; MathSciNet unchecked.

## Ideas to push past 3/5 (untested)
- Better heights: R_(d,e) may share large common factors across pairs, or be much smaller than Hadamard; measure
  log|R_(d,e)| / (d e log D) numerically. A height bound D^(4-delta) would give exponent below 3/5.
- Use only pairs with e = d + 1 or small e - d (gap structure of a fibre), if a fibre can be shown to contain many
  such triples; fewer resultants means a smaller total height.
- Large sieve over the joint root sets instead of Markov on one prime at a time.
