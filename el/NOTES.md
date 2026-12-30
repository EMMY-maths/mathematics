# Rough notes (Eswarathasan-Levine)

These are working notes, in date order where it matters. Other files cite the sections by name.
Claims are labelled as in `../FINDINGS.md`. Anything without a label is an idea, not a result.

## Step formula (27 Dec 2026; multi.py)

Write a member n of J_p as n = p m + r with 0 <= r < p. For a member, x_m = H_m / p is a p-adic integer.
Write its digits as x_m = h + p h2 + ... .

- For p >= 5, Wolstenholme's theorem makes each full block of p terms vanish mod p^2. Then the child's first
  digit is h' = h2 + (H_r + h)/p - (m mod p) * H2_r (mod p), where H2_r = sum_{k <= r} 1/k^2.
  This is a written proof, AI-checked; the Lean version is `lean/ELStep.lean`.
- Computed: this formula gives 0 misses on every parent-child step for p = 11 (635 steps) and p = 19.
- So a child's type is a function of (h, h2, the parent's last digit, r). It is not a function of (h, r).
  For p = 11: 0 of 521 keys conflict, against 11 of 11 for (h, r).
- What this means: each generation uses one more p-adic digit, so the tree is a fixed map on the p-adic
  integers, not a finite-type branching process. The step x_child = (x_parent + S) / p, allowed only when p
  divides the top, has the shape of the Collatz map in its 2-adic form. That reading is ours. The recursion itself
  is Boyd's (1994).
- Literature check: no source we found links Eswarathasan-Levine to Collatz-type maps. Conway (1972) showed that
  general Collatz-type maps are undecidable, so the shape of the map alone cannot prove finiteness.

## Strassmann / Newton polygon

For fixed r, the state of p^k m + r is a p-adic power series in m. Strassmann's theorem says a nonzero p-adic power
series has finitely many zeros in a disc. The hope was to bound the whole tree this way. It failed; see "Two independent AI reviews".

## Depth test for 1381 (28 Dec 2026; levels.py, depth-run.txt)

- Correction (30 Dec 2026, from an independent review): the 215 trees below leave out four primes whose runs were
  long or stopped by a limit: 83 (finished, depth 338, `out/levels-83.txt`), 397 (depth at least 385), 1093 (at
  least 142) and 1277 (at least 114, `depth-run2.txt`). The bullets below the redo are kept as first written.
- Redo with all 219 trees (30 Dec 2026; `depth_redo.py`, run from el/), unfinished runs as lower bounds:
  pooled children per member 0.9987, variance per member 2.02 (3,372 generation steps). The earlier "variance 2.7
  to 3.1" does not reproduce; 2.02 is what mirror pairs predict. Deepest: 397 (dies at level 1815, published),
  83 (338), 661 (173), 127 (145), 1093 (>= 142), 1231 (141), 1277 (>= 114), 1259 (107).
  Trees reaching depth 100: at least 8; the critical model (Kolmogorov, 2/(sigma^2 n) per first-generation member,
  sigma^2 = 2.02) expects 4.0, Poisson P(>= 8) = 0.05. Depth 140: 6 against 2.9 (P = 0.07). Depth 300: 2 against
  1.3 (P = 0.39). The formula was checked by simulation (0.0111 against 0.0100). The thresholds were chosen after
  looking, so this is a mild excess of long trees, not a significant one. Heuristic.
  With sigma^2 = 2.02, depth 3800 among the primes up to 1381 is about a 1-in-10 event, and about one such tree is
  expected among the 1,944 primes up to 16,843. So 1381 is still not an outlier.
- Computed, from the real generation sizes of 215 trees (primes 3 to 1380, without 83, 397, 1093, 1277): mean children per member
  about 1.007, offspring variance about 2.7 to 3.1. The variance is not 1, because children come in mirror pairs.
- Deepest trees: 661 (depth 173), 127 (145), 1231 (141). Four of 215 reach depth 100; the critical model predicts 3.2.
- Under that model, depth 3800 or more (1381's depth, from Carofiglio-Cherubini-Gambini 2025) is about a 1-in-12
  event among primes up to 1381. The AI reviews corrected this: all 1,944 primes up to 16,843 have been tested (Carofiglio-Cherubini-Gambini 2025), so one such
  giant is expected.
- Traits tested against depth, with the rule fixed before computing (2000 shuffles, Bonferroni over 6 traits):
  Bernoulli irregularity, Euler irregularity, maximum fibre, p mod 4, p mod 8 and first-generation size.
  Only first-generation size passes, and the model predicts that one. Nothing marks 1381 out.
- 397: an early run stopped at a 10-million-check limit with 25,454 members; a longer run (`out/levels-397.txt`)
  reached depth 385 with 74,784 members, so |J_397| >= 74,784. The published exact value is 701,533 (Carofiglio-Cherubini-Gambini 2025; see LIT-UNCLEAR.md).

## Two independent AI reviews (28 Dec 2026)

Two AI models reviewed these notes separately. Their corrections, checked by us:

- "Mean 0.999, so the process is critical" is circular: every finished tree has this mean.
- Equal conditional means do not show mixing.
- "Z_p = 1 means a harmonic prime" is wrong. It also needs -w to be missing from {H_r mod p}, where
  w = H_(p-1)/p^2 = -B_(p-3)/3 (mod p).
- Strassmann on the tree fails three ways. An infinite branch adds digits at the low end, so it does not converge
  in Z_p. Strassmann counts zeros in a disc, not points on a tree. A slope sign was wrong.
- New lead: weighted common-root resultants give a fibre bound of p^(3/5 + eps) for almost all primes. It was
  re-derived from scratch in `rederive-3-5.md`, and its counting core is in Lean (`../lean/ThreeFive*.lean`).

## phi(p-1) test (28 Dec 2026)

Computed: the Spearman correlation of log|J_p| with four measures of the factor structure of p-1 (number of
divisors, v2(p-1), whether 3 divides p-1, largest prime factor over p). On 149 primes from 7 to 1000:
rho = +0.14, +0.05, +0.16 and -0.08. All lie inside the 95% shuffle band (about 0.17 to 0.19). No effect seen.

## Polynomial twin (28 Dec 2026)

No function-field analogue of the conjecture was found in three searches. The nearest work is Thakur's power sums
over monic polynomials. The obstacle: H_n uses the order 1..n, and polynomials have no natural order. A twin would
need a digit order. This is parked.

## EL-Collatz search (27 Dec 2026)

Two rounds of literature search: Lagarias's 3x+1 bibliographies, Siegel's (p,q)-adic papers and Conway (1972).
None places Eswarathasan-Levine among Collatz-type maps. This is a bounded search, not proof that no such paper
exists.
