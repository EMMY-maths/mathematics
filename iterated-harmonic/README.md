# Iterated harmonic numbers (started 30 Dec 2026)

## The problem

h_1(n) = 1 + 1/2 + ... + 1/n. For j >= 2,

    h_j(n) = sum_{k=1}^{n} 1 / (k * h_1(k) * h_2(k) * ... * h_{j-1}(k)).

**Conjecture** (Ash, Ash, Ash and Plaza): for every j >= 2, h_j(n) is an integer only at n = 1.

For j = 1 this is the classical theorem that H_n is never an integer for n >= 2. Its proof shows that the
reduced denominator is always even.

## Sources

- J. M. Ash, M. Ash, R. Ash, Á. Plaza, "Iterated harmonic numbers", arXiv:2303.02832 (2023);
  The College Mathematics Journal (2026), doi:10.1080/07468342.2026.2621673.
- Lean statement: google-deepmind/formal-conjectures, `FormalConjectures/Arxiv/2303.02832/IteratedHarmonic.lean`,
  tagged `research open`. A copy, unchanged, is in `formal/` with that project's Apache-2.0 licence.
  It was taken at commit 384a0d0e79b08027ae992a3feda8fa75c794806a (30 Dec 2026):
  https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/Arxiv/2303.02832/IteratedHarmonic.lean
  Nothing in this folder proves or partly formalises its theorem `iteratedHarmonic_intCast_iff`. The copy is for
  reference only, and it builds only inside formal-conjectures (it needs `module` and `FormalConjecturesUtil`).
- MathWorld, "Iterated Harmonic Number": https://mathworld.wolfram.com/IteratedHarmonicNumber.html
- MathDB entry 357631 lists the problem, with no progress recorded (checked 30 Dec 2026).
- Related but different: the constants C_H(r) left by iterated harmonic sums (a "telescoping representation"
  preprint answering a MathOverflow question). That work is about asymptotics, not integrality.

## What the paper reports (in our words)

- j = 2: in the paper's run (planned to n = 40,000, stopped at n = 27,477 by system limits) the denominator of h_2(n) is always odd, so the j = 1 proof cannot be copied.
  The power of 3 in it is 1 for n = 2..53, and after that it alternates irregularly between 0 and 1.
- The authors guess that odd j behave like j = 1, so they could be proved by showing the denominator is even.
  They expect even j to be hard.

## What we have computed (`scan.py`, exact fractions)

The paper's own tables (j = 2 to n = 27,477) were read on 30 Dec 2026. What follows agrees with them.

`python scan.py 40 4` prints, for j = 2, 3, 4 and n = 2..40, whether h_j(n) is an integer, and the powers of 2
and 3 in its denominator.

- No integer values were found (n <= 40, j <= 4).
- j = 2: the denominator is always odd, and divisible by exactly 3^1. This agrees with the paper.
- j = 3: the power of 2 is 2 for n = 2..11, 0 at n = 12, 3 for n = 13..31 and 6 for n = 32..40.
  So a proof using only the prime 2 fails for j = 3 as well. The paper already reports this (n <= 2000).
- j = 4: the power of 2 is 0 for n = 2..11, then 3. The power of 3 varies between 0 and 2 (it is not monotone).

## Earlier work found afterwards (30 Dec 2026)

Two public, unrefereed repositories got here first. We found them only after the work below was done:
- [IKKNIGHT/S1-Proofs](https://github.com/IKKNIGHT/S1-Proofs) (pull request 6, merged 8 Dec 2026): the reduction below, with a Lean proof (`Problems/IteratedHarmonic/PadicReduction.lean`), and the
  condition checked numerically for p < 10^6.
- [sashwathsk2588/conjecture-proofs](https://github.com/sashwathsk2588/conjecture-proofs) (from 21 Dec 2026): Lean proofs of the 3-adic rule and a general p-adic law (which gives our 5-adic rule), and of
  non-integrality for 2 <= n < 4 x 5^2154, far beyond our range below.
We have not checked their Lean code. What follows is our independent route to the same kind of results.

## A reduction for j = 2 (30 Dec 2026)

*Credit:* two AI models (OpenAI GPT-6.3 Astra and Claude Opus 5.5) were asked, from public information only,
for strategies. Both proposed this Bertrand-prime argument independently. Opus 5.5 also proposed the
one-crossing-per-integer idea used below, and GPT-6.3 Astra proposed the size bound and the small-prime rules.
Every claim was then checked by us with the scripts here. One claim failed (see Dead ends).

Write D_2(k) = h_2(k) - h_2(k-1) = 1/(k H_k), and v_p for the p-adic valuation.

**Lemma.** Let p >= 5 be prime and p <= n < 2p. Then h_2(n) - h_2(p-1) is p-integral.

*Proof.* For p <= k < 2p, exactly one term of H_k, namely 1/p, has p in its denominator, so v_p(H_k) = -1.
Then v_p(D_2(k)) = -v_p(k) + 1, which is 0 at k = p and 1 otherwise. Every term of
h_2(n) - h_2(p-1) = D_2(p) + ... + D_2(n) is p-integral. QED.

**Reduction.** Suppose every prime p >= 5 divides the denominator of h_2(p-1). For n >= 10, Bertrand's
postulate gives a prime p with n/2 < p <= n. Then p >= 5 and n < 2p, so by the lemma p divides the denominator
of h_2(n), and h_2(n) is not an integer. The cases 2 <= n < 10 are checked directly (`scan.py`). So the
conjecture for j = 2 would follow.

This is the classical Bertrand argument that H_n is never an integer, moved to the next level. The paper uses Bertrand only for j = 1,
and it does not discuss h_2(p-1).

**Why the condition is plausible.** For k < p, v_p(D_2(k)) = -v_p(H_k). By Wolstenholme's theorem,
v_p(H_{p-1}) >= 2. If no other k < p-1 reaches that valuation, the pole at k = p-1 stands alone and cannot cancel.
A tie needs p^2 to divide the numerator of some earlier H_k, which is rare.

**Computed (`witness.py`, exact arithmetic mod p^12):** the condition holds for every prime 5 <= p <= 20000.
A tie occurred only at p = 11, 43 and 1153, and in each case the tied terms did not cancel.
So this is not a proof. The missing piece is a reason that ties never cancel, or that some prime in (n/2, n]
always avoids a tie.

## A computed range for j = 2: no integer below 1.89 x 10^23

This is computed, not proved for all n. It extends the paper's computation, which reached n = 27,477.

1. **h_2 only crosses each integer once.** h_2 is increasing, so h_2(n) = m can only happen at the first n with
   h_2(n) >= m.
2. **Upper bound.** For k >= 2, 1/(k H_k) = (H_k - H_{k-1})/H_k <= log(H_k / H_{k-1}), because (x-y)/x <= log(x/y)
   for x >= y > 0. Summing gives h_2(n) <= 1 + log H_n. With H_n <= 1 + ln n, h_2(n) < 5 for every
   n < e^(e^4 - 1), which is about 1.89 x 10^23. Since h_2(n) > 1 for n >= 2, below that point only m = 2, 3 and 4 need checking.
3. **m = 2 and m = 3.** These are covered by `witness.py` (all primes up to 20000) and the lemma, which together
   cover every n from 10 to 39,993 (twice the prime 19997, minus one). h_2 crosses 2 at n = 12 and 3 at n = 2197.
4. **m = 4.** `certify.py` (output in `certify-result.txt`) gives rigorous bounds (interval arithmetic for k <= 10^5, then
   ln k + gamma < H_k < ln k + gamma + 1/(2k) and integral comparison for the tail):
   h_2(2,500,000,000) <= 3.98797 and h_2(5,000,000,001) >= 4.01868, so h_2 crosses 4 inside the window
   [p-1, 2p) of p = 2,500,000,001; likewise h_2(2,000,000,010) <= 3.97788 and h_2(4,000,000,021) >= 4.00890 for
   p = 2,000,000,011. A long-double sum (`big.c crossing`) agrees and puts the crossing near n = 3.2715 x 10^9;
   the exact n is not needed. The primes p = 2,500,000,001 and
   2,000,000,011 are both non-degenerate (`big.c degen`, exact arithmetic mod p^2): no k <= p-2 has p^2 dividing
   the numerator of H_k. So, as in the reduction, p divides the denominator of h_2(n) for all p-1 <= n < 2p,
   including the crossing.

Together: h_2(n) is not an integer for any 2 <= n < 1.89 x 10^23. Steps 3 and 4 rest on computations
(`witness.py`, `big.c degen` mod p^2, and the interval bounds of `certify.py`); steps 1 and 2 and the lemma are
written proofs, AI-checked. Primality of the two large primes was checked with sympy. Results: `big-result.txt`.

## Exact rules for small primes (j = 2)

Let N_b(n) count the a >= 0 with b * p^a <= n.

- 2: v_2(h_2(n)) >= 0, and the numerator is odd exactly when floor(log2 n) is even.
- 3: 3 h_2(n) = N_2(n) - N_7(n) + N_22(n) (mod 3), using J_3 = {2, 7, 22}. In particular, 3 divides the
  denominator exactly when the right side is not 0 mod 3.
- 5: v_5(h_2(n)) = -2 exactly when 5 does not divide N_4(n). This matches the paper's table: -2 for
  n = 4..2499, 0 or -1 for n = 2500..12499, and -2 again from 12500.

All three were computed for n <= 20000 by `padic.py`. A stronger rule mod 25 was proposed and fails first at
n = 2500; see [Dead ends](#dead-ends) below. The 3- and 5-adic rules come from the scaling p^a H_{p^a m} = H_m (mod p^2) and
from the known small sets J_3 and J_5. Written proofs are still to do.

## A longer window (1 Jan 2027)

The window above extends to p-1 <= n <= p r(p) - 1, and a density of good primes would suffice in place of
every prime. See [long-window/](long-window/). The density condition is open.

## Dead ends

- A proposed rule mod 25, 25 h_2(n) = 3 N_4 + 15 N_24 (mod 25), is false. At n = 2500 it predicts v_5 = -1,
  but the true value is 0. A claimed lower log-density of 74/75 for non-integral n rested on it, so that claim
  falls. Using only the 3-adic rule and the weak 5-adic rule gives at most 14/15, and that derivation is unchecked.
- A purely 2-adic proof fails for j = 2 (always odd) and for j = 3 (h_3(12)).
- An AI model (GPT-6.3 Astra, 30 Dec 2026) claimed that the base-2 Wieferich primes 1093 and 3511 give ties,
  with p^2 dividing H_{(p-1)/2}. False: exact computation gives v_p(H_{(p-1)/2}) = 1 at both, and no k < p-1 has
  p^2 | H_k. Its algebra slipped: q_p(2) = pQ makes -2 q_p(2) divisible by p only once.

## Plan

1. j = 2: prove that p divides the denominator of h_2(p-1), at least for primes without a tie; then deal with ties.
2. Measure. For which primes p, and for which n, is the p-adic valuation of h_j(n) negative? Is there a rule
   that picks a surviving prime for every n?
3. Size argument: h_j(n) grows like the j-times iterated logarithm. It can be an integer only when it crosses
   one, which happens at a sparse set of n. Combine this with a lower bound on the denominator.
4. Only then, Lean: any lemma that is proved goes beside the DeepMind statement, with a deliberately wrong
   copy that must fail.

Status: early research. The reduction is a written proof (AI-checked); its condition is only computed.
