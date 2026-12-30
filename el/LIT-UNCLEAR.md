# Literature: the two "unclear" items (28 Dec 2026, about 10:30 am)

Searched with web search (extended) and Perplexity. The searches
were fewer than planned. Repositories were seen only as search results, not opened.

## A. Lean proof of the step congruence H*(pm + r) = H(r) - p m H2(r) mod p^2

Verdict: NOT NEW AS MATHS; probably first as this exact Lean statement, which is of small value.
- The congruence itself is classical: it is the mod p^2 form of Eswarathasan-Levine 1991, Theorem 3.1, used by Boyd
  1994 and Carofiglio-Cherubini-Gambini 2025 (arXiv 2503.15714).
- Wolstenholme's theorem was not in Mathlib as of 2026 (authors' own statements, not checked against Mathlib source).
  It has been formalized several times in 2026, all outside Mathlib:
  - Deep Vision paper, arXiv 2604.16507 (binomial form, about 800 lines);
  - github.com/ARGO-LABORATORY/Wolstenholme_1862;
  - github.com/fahad-96/wolstenholme-zolotarev (has sq_dvd_harmonic_num, two_le_padicValRat_harmonic);
  - github.com/sashwathsk2588/conjecture-proofs, Wolstenholme.lean: v_p(sum_{i<p} 1/(pq + i)) >= 2 for p >= 5 and
    any q. This is the closest match: it is our congruence for a full block (r = p - 1).
- The conjecture statement itself is in google-deepmind formal-conjectures
  (FormalConjectures/Wikipedia/EswarathasanLevineConjecture).
- No Lean file for the partial-block step (general r, with the second-order H2 term) was found.
- Use: our file could take Wolstenholme from one of those repositories instead of assuming it. Not a discovery.

## B. Alternating harmonic numbers A_n = 1 - 1/2 + 1/3 - ...: is the set {n : p | numerator(A_n)} finite?

Verdict: OPEN AND APPARENTLY UNSTUDIED AS A PER-PRIME FINITENESS QUESTION; the data we have is not a discovery.
- No paper found that states or proves finiteness (or infinitude) of that set for a fixed odd prime.
- Nearby work, none of it on this question:
  - van Doorn, arXiv 2411.03073 (periodic signed sums sum r_i/i): denominators, and arbitrarily large prime divisors
    of numerators; it calls the ordinary per-prime question unsolved and says nothing per prime for alternating sums;
  - arXiv 2610.26622, "On the denominators of signed harmonic sums": denominators stay constant on a density-one set;
    the alternating sum is one example;
  - Kamano: 3-adic only (seen earlier);
  - OEIS A334981 (prime-square divisors of alternating numerators) and A128820;
  - Zhao math/0303043 and Altuntas 2023: higher powers 1/k^s, not alternating.
- So the alternating analogue of the Eswarathasan-Levine conjecture looks unstated in print. Stating a natural
  analogue and computing a few families (our p = 7 and 13 runs) is a small observation, not a result. A real result
  would be a proof for one prime (as Eswarathasan-Levine did for p = 3, 5, 7), or a tree-step law for A_n.

## Also asked: Erdos #291 forum thread (Sanna's comment)
Not reached this time (no new route tried beyond search). Still to check by hand.

## Overall status of our candidate items
- M_p table to 3 million and the per-prime bound #J_p(x) <= 2 M_p x^(log M_p / log p): not found (LIT-FIBRES.md).
- EL-Collatz reading: not found (NOTES.md, deep search 27 Dec).
- 1381 depth/trait test: not found; it is a measurement, not a theorem.
- Lean step: known maths, minor formalization.
- Alternating analogue: question apparently unstated in print; our data is small.

## Update 28 Dec 2026, ~4 pm: CCG 2025 paper read in full, Erdős #291 page read
Carofiglio, Cherubini, Gambini, Bull. Aust. Math. Soc. 113 (2026) 15-25 (open access, CC BY):
- J_p finite for all p <= 16843 except possibly 1381; |J_83| = 43038, |J_127| = 3515, |J_397| = 701533 exact,
  |J_1381| >= 7521563 (stopped at level 3800). Extinction levels: M_397 = 1815, M_1381 >= 3801.
- 1381: at level 1663 there are 2501 members but only ONE has descendants down to level 3800 (a single surviving line).
- Boyd's series H_pn - H_n/p = sum_k c_k p^(2k) n^(2k) (Boyd 1994 Thm 5.2) is their engine.
- Parity (odd |J_p|) explained by Boyd's model, Sect. 6.2: confirms our pairing is known.
- No table of the largest number of children per member (our "crowding" M_p). Still looks unreported.
Erdős #291 page and comments (Woett, Bloom): p divides gcd(a_n, L_n) iff the leading base-p digit k of n is in
J_p ∩ [1, p-1]; Woett (and Wu-Chen JNT 175, 2017, Lemma 2.4) bound that first-level count by (3^(2/3)/2) p^(2/3).
Effect on our claims:
- Our per-prime size bound #J_p(x) <= 2 M_p x^(log M_p / log p) is the Wu-Chen method with our measured crowding in
  place of their general ~p^(2/3) bound. The idea is NOT new; only the numbers (and so the per-prime exponents) are.
- The crowding table to 3 million (max 22) remains, as far as checked, new data.
