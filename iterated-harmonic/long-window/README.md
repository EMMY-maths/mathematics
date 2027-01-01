# A longer window and a density condition for j = 2 (1 Jan 2027)

h_2(n) = sum_{k<=n} 1/(k H_k). Call a prime p *good* if p divides the denominator of h_2(p-1). The known reduction
(posted earlier in IKKNIGHT/S1-Proofs, and found independently here) says: if p is good, h_2(n) is not an integer
for p-1 <= n <= 2p-1; so "every odd prime is good" would prove the conjecture for j = 2.

This folder weakens that target from "every prime is good" to "enough primes are good". It does not prove the
conjecture: the density condition below is open.

*Credit:* the statements were proposed by an AI model (OpenAI GPT-6.3 Astra, 30 Dec 2026), asked from public
information only. A separate Claude agent then proved or checked each one ([PROOF.md](PROOF.md)), tested them
exactly ([check.py](check.py), [check-result.txt](check-result.txt)), and had the write-up refereed by a second model
(Claude Fable 5.2, [referee-report.txt](referee-report.txt)), whose fixes are included. No person has checked it. Claim 1 (the longer window) is also checked by Lean, kernel only:
[../../lean/H2Window.lean](../../lean/H2Window.lean), result in [lean-result.txt](lean-result.txt). Claims 2 and 3 are not checked by Lean.

*Novelty (searched 1 Jan 2027):* claim 1 is a short step from the classical Eswarathasan-Levine and Boyd lemma and the
2p-1 window argument, and is probably not new in substance. Claim 2 is elementary. Claim 3 (a density of good primes
suffices) was not found anywhere we could read. Read in full and not containing claims 1 or 3: the
journal version of arXiv:2303.02832 (with N. McNew) and Boyd 1994. Eswarathasan-Levine 1991 (read in full) does
not contain them either; its identity (2.4), H(n) is p-integral exactly when floor(n/p) lies in J(p), is the fact the
window rests on, since p r(p) is the first n >= p with H(n) p-integral.

## Results

Let r(p) be the least r >= 1 with p dividing the numerator of H_r.

1. **Longer window.** If p is odd and good, then v_p(h_2(n)) = v_p(h_2(p-1)) < 0 for every p-1 <= n <= p r(p) - 1.
   The argument cannot reach further: the term at k = p r(p) always has p in its denominator.
   Proved (written, AI-checked); Computed for primes 5..59.
2. **r(p) grows.** log p <= psi(r) + log(1 + log r) with r = r(p), so r(p) >= (log p - log(1 + log p))/1.03883
   (using Rosser-Schoenfeld) and r(p) >= (1 - o(1)) log p. Proved (written, AI-checked). The bound is nearly attained:
   r(137) = 5 and r(7129) = 9.
3. **Density suffices.** If the number of good primes up to x is at least (1 + delta) x/(log x)^2 for all large x,
   then h_2(n) is not an integer for all large n. An unconditional form (Theorem 3E in PROOF.md) says exactly which
   n a given supply of good primes covers. A sufficient condition: the total number of "double zeros" (k <= p-2 with
   p^2 dividing the numerator of H_k), summed over p <= x, is at most (1 - delta) pi(x). Proved (written, AI-checked).
   The thresholds for explicit delta are floating-point estimates.
4. **Computed.** Every odd prime up to 20000 is good. Double zeros occur only at p = 11, 43 and 1153, one each.
   The windows of good primes p <= 20000 cover every 2 <= n < 399,860,012.
5. A 5-adic statement in the same answer, 25 h_2(n) = 3 L(n) (mod 5) with L(n) the number of a >= 0 with 4 x 5^a <= n,
   is correct but **known**. It is the 5-adic law proved in Lean in sashwathsk2588/conjecture-proofs, reduced mod 5.

## Is it new?

Items 1 to 3 were not found in the sources checked on 1 Jan 2027: the source paper (arXiv:2303.02832),
IKKNIGHT/S1-Proofs (its window stops at 2p-1), sashwathsk2588/conjecture-proofs (its route is p-adic laws for
fixed primes), the Left to Solve page for the problem (its two reductions are size bounds), and a web search.
That is not the same as new. Item 1 is a short step beyond the 2p-1 window; its interest is what it allows in item 3.

## What was not checked

The Rosser-Schoenfeld and Dusart constants are cited, not re-proved. The N0 in the asymptotic form is effective but
was not computed. Other remarks in the same AI answer (reflection congruences, the p = 11 example, density > 1/2)
were not checked.
