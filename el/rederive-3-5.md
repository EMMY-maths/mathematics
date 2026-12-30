# Independent re-derivation of the 3/5 almost-all fibre bound (Claude, 28 Dec 2026, evening)

Written from scratch by an AI model (Claude) without copying an earlier AI draft of the argument (OpenAI GPT-6.3 Astra; unpublished), then compared with it. Notation: for a prime p and a residue c,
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

## Step 4. Common roots cost valuation (Lemma 2; NOT yet in Lean)
For p > D the leading coefficient d of f_d' is a unit mod p, so the Sylvester matrix reduces to that of the reduced
polynomials. t distinct common roots mod p give a common factor of degree >= t, so the reduced Sylvester matrix has
corank >= t; over Z_(p) that means at least t invariant factors divisible by p, so p^t | R_(d,e).
The model writing this note checked this step itself; it is standard (corank over F_p = number of Smith invariants divisible by p).

## Step 5. Heights and Markov
Hadamard: log|R_(d,e)| << d e log D, so sum over pairs << D^4 log D. Summing v_p over primes:
sum over P < p <= 2P of T_p(D) log p <= sum over pairs of log|R_(d,e)|, so sum_p T_p(D) << D^4 (using D < P).
Take D = 8 P^(2/5 - eps). Then 2p/D <= P^(3/5+eps)/2, so M_p > P^(3/5+eps) forces T_p(D) >= P^(3/5+eps)/3 for large P.
Number of such p in (P, 2P] << D^4 / P^(3/5+eps) << P^(1 - 5 eps), against about P / log P primes there.

## Verdict
This derivation agrees with the unpublished AI draft and an unpublished AI referee report at every step. Exponent bookkeeping checked:
8/5 - 4eps - 3/5 - eps = 1 - 5eps. The limit of the method is 3/5 (need D^4 / P^theta = o(P) with D ~ P^(1-theta)).
Remaining risk: (a) Steps 1-5 are now machine-checked in non-asymptotic form (lean/ThreeFiveFinal.lean, final_count_D4); the eps-statement and dyadic sum are written proofs, not machine-checked;
(b) novelty: not found in zbMATH or Google Scholar citing lists of Wu-Chen 2017 and Sanna 2016; MathSciNet unchecked.

## Ideas to push past 3/5 (untested)
- Better heights: R_(d,e) may share large common factors across pairs, or be much smaller than Hadamard; measure
  log|R_(d,e)| / (d e log D) numerically. A height bound D^(4-delta) would give exponent below 3/5.
- Use only pairs with e = d + 1 or small e - d (gap structure of a fibre), if a fibre can be shown to contain many
  such triples; fewer resultants means a smaller total height.
- Large sieve over the joint root sets instead of Markov on one prime at a time.
