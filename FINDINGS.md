# Findings

Every row carries one or more of these labels:

- **Proved (Lean)**: the statement is checked by the Lean proof checker (results in [lean/check-result.txt](lean/check-result.txt)).
  Its `*Bad` copy, altered so that the same proof must fail, is rejected.
- **Proved (written, AI-checked)**: a written proof, checked step by step by AI models (and by scripts where noted).
  No person has checked it, and it is not machine-checked.
- **Computed**: an exact computation, reproducible with the script named. It is evidence, not proof.
- **Heuristic**: a comparison with a probability model. It suggests, it does not show.
- **Known**: already in the literature. We rediscovered or re-checked it.
- **May be new**: not found in the sources we checked. That is not the same as new.

Nothing here is claimed as a discovery.

Notation: H_n = 1 + 1/2 + ... + 1/n. For a prime p, v_p is the exponent of p in a rational number (negative when
p divides the denominator). A "fibre" is the set of r < p with the same value of H_r mod p.

## Eswarathasan-Levine conjecture ([el/](el/))

For a prime p, J_p is the set of n >= 1 with p dividing the numerator of H_n.
The conjecture (Eswarathasan and Levine, 1991) is that J_p is finite for every p. It is open.

| Result | Label | Where |
|---|---|---|
| J_3 = {2, 7, 22} and J_5 = {4, 20, 24}, complete | Known (EL 1991); Proved (Lean) | [lean/ELSmall.lean](lean/ELSmall.lean) |
| {p-1, p^2-p, p^2-1} lies in J_p for every prime p >= 5 | Known (EL 1991); Proved (Lean), with inlined proofs of Wolstenholme's congruences | [lean/ELThree.lean](lean/ELThree.lean) |
| Step congruence H*(pm+r) = H(r) - p m H2(r) (mod p^2) for primes p >= 5, with Wolstenholme's congruences as hypotheses (H* omits the multiples of p) | Known (the mod p^2 form of EL 1991 Thm 3.1, used by Boyd 1994); Proved (Lean). We did not find an earlier Lean version | [lean/ELStep.lean](lean/ELStep.lean) |
| Family trees for 7, 11, 83, 127 and others rebuilt; they match Boyd 1994 and Carofiglio-Cherubini-Gambini 2025 | Known; Computed | [el/el.py](el/el.py), [el/out/](el/out/) |
| Boyd's table has wrong counts for 19, 47 and 59 (correct: 25, 24, 23) | Known (OEIS A092103, Alekseyev 2012) | [el/sweep.py](el/sweep.py) |
| Child-count rule and mirror pairing of children | Known (EL 1991, Thm 3.1 and eq. 5.8) | [el/state.py](el/state.py), [el/pairs.py](el/pairs.py) |
| Position and hidden state look independent across generations (correlation -0.002 for p = 127). Weak evidence only: equal conditional means do not show independence (see DEAD-ENDS) | Computed | [el/pairs.py](el/pairs.py) (correlation), [el/mix.py](el/mix.py) (conditional means) |
| "Twin" families: for 1 <= r <= p-1, T_n = sum_{k=0..n} 1/((p-1)k + r), and the members are the n with p dividing T_n. All 148 families for p = 3..31 are finite (138 without r = p-1, which is the classical J_p shifted by one). If g = gcd(r, p-1) > 1, T_n is 1/g times the same kind of sum with step (p-1)/g; the self-similarity holds for any step dividing p-1. No published finiteness result for these sums was found (searched 30 Dec 2026; closest: Altuntas 2024, Wu-Yan 2024 on denominators). For p = 17..31 they hold 2,593 members in total, against a median of 25,998 in the coin-flip model | May be new; Computed (finiteness); Heuristic (model comparison) | [el/twins/](el/twins/), [el/out/twintree-small.txt](el/out/twintree-small.txt), [el/out/twintree2.txt](el/out/twintree2.txt) |
| Abstract descent lemma for twins: a level with no roots gives an empty family. That the real twin sums satisfy its hypothesis is a written argument, not in Lean | Proved (Lean) for the abstract lemma | [el/lean/ELTwinDescent.lean](el/lean/ELTwinDescent.lean) |
| Let M_p be the size of the largest fibre. For every fixed 0 < eps < 2/5, the number of primes p <= x with M_p > p^(3/5 + eps) is O(x^(1 - 5 eps)), so these primes have relative density 0. (Known bound for every p: M_p << p^(2/3), Sanna 2016, Wu-Chen 2017.) A first draft of the argument came from an AI model (OpenAI GPT-6.3 Astra); Claude re-derived it independently | May be new; Proved (written, AI-checked); its counting core Proved (Lean) | [el/rederive-3-5.md](el/rederive-3-5.md), [lean/ThreeFiveFinal.lean](lean/ThreeFiveFinal.lean) |
| M_p for all primes p < 3 x 10^6: the largest value is 22 | Computed | [el/bigtable.py](el/bigtable.py), [el/bigtable-3e6.txt](el/bigtable-3e6.txt) |
| 1381 is not an outlier: all 1,944 primes up to 16,843 have been tested (Carofiglio-Cherubini-Gambini 2025), and among that many one long family is expected. Redone with all 219 trees below 1381: 8 reach depth 100 where a critical branching model expects 4.0 (P = 0.05, thresholds chosen after looking); see el/NOTES.md | Heuristic | [el/levels.py](el/levels.py), [el/depth_redo.py](el/depth_redo.py), [el/depth-run.txt](el/depth-run.txt) |
| The tree of 1381 to depth 300 (and of 83, complete) behaves as a critical branching process predicts, with the predictions written before computing: the deep line has no preferred residue class or mirror side, its ancestors have 3.05 children on average (size-biased model: 3.048), and no period or repeating state appears along it. The end of the 1381 tree (beyond level 3800) was not reached | Heuristic; Computed (trees, checked against el.py with 0 mismatches on the deepest lines) | [el/p1381/](el/p1381/) |
| Twins pm + r and pm + p-1-r share the next-digit state exactly when H2_r = 0 (mod p) or m = (p-1)/2 (mod p). Follows from the mod p^2 step rule; not found in EL 1991 or Boyd 1994, probably known | Proved (written, by hand); Computed (817 of 817 pairs for 83, 73 of 73 for 1381) | [el/p1381/NOTES.md](el/p1381/NOTES.md) |

On the novelty of the 3/5 bound:
- The argument combines Sanna's gap lemma (Sanna 2016, Lemma 2.2: equal values of H mod p at distance d give a
  root of f_d') with the resultant method for exceptional primes, used on the same polynomials (x_1+Z)...(x_v+Z) by
  Bourgain, Garaev, Konyagin and Shparlinski (J. Anal. Math. 2014, arXiv:1210.6429, Section 4). So at most its
  application to the fibres of H_r may be new.
- Searched: zbMATH Open, arXiv titles and abstracts, and the OpenAlex citation lists of Sanna 2016 (25 works) and
  Wu-Chen 2017 (17 works); none bounds M_p for almost all primes. Not searched: MathSciNet, Google Scholar.
- Nearest related work not yet read (paywalled): Garaev, Luca and Shparlinski, "Distribution of harmonic sums and
  Bernoulli polynomials modulo a prime", Math. Z. 253 (2006) 855-865, which treats harmonic sums mod p on average
  over p.
- The wider literature, including results for n! and other sequences, has not been searched.

Of its proof, the last two steps (the eps statement and the sum over dyadic ranges) are written proofs. The Lean
part is the non-asymptotic count `ThreeFive.final_count_D4`.

## Iterated harmonic numbers ([iterated-harmonic/](iterated-harmonic/))

h_1(n) = H_n and h_j(n) = sum_{k<=n} 1/(k h_1(k) h_2(k) ... h_{j-1}(k)); so h_2(n) = sum_{k<=n} 1/(k H_k). The conjecture is that h_j(n) is never an integer for n >= 2.

| Result | Label | Where |
|---|---|---|
| h_2(n) has an odd denominator for n <= 40, so a 2-adic proof fails for j = 2 | Known (the paper, to n = 27,477); Computed | [iterated-harmonic/scan.py](iterated-harmonic/scan.py) |
| h_3(12) has an odd denominator, so a purely 2-adic proof also fails for j = 3 | Known (the paper, n <= 2000); Computed | [iterated-harmonic/scan.py](iterated-harmonic/scan.py) |
| Reduction for j = 2: if every prime p >= 5 divides the denominator of h_2(p-1), then h_2(n) is never an integer for n >= 2 | Known: found independently, but already posted with a Lean proof in [IKKNIGHT/S1-Proofs](https://github.com/IKKNIGHT/S1-Proofs) (pull request 6, merged 8 Dec 2026), which also checked the condition for p < 10^6; Proved (written, AI-checked) | [iterated-harmonic/README.md](iterated-harmonic/README.md) |
| That condition holds for every prime 5 <= p <= 20000 (ties only at 11, 43, 1153, none cancelling) | Computed | [iterated-harmonic/witness.py](iterated-harmonic/witness.py) |
| h_2(n) is not an integer for any 2 <= n < 1.89 x 10^23 (the paper computed to n = 27,477) | Superseded: [sashwathsk2588/conjecture-proofs](https://github.com/sashwathsk2588/conjecture-proofs) (from 21 Dec 2026) proves in Lean that h_2(n) is not an integer for 2 <= n < 4 x 5^2154 (about 1.5 x 10^1506), from its 5- and 13-adic laws. Ours: Computed: Bertrand reduction; witness.py for n < 39,994; exact mod p^2 checks for p = 2,000,000,011 and 2,500,000,001; their windows certified with interval bounds | [iterated-harmonic/README.md](iterated-harmonic/README.md), [big.c](iterated-harmonic/big.c), [certify.py](iterated-harmonic/certify.py), [big-result.txt](iterated-harmonic/big-result.txt) |
| 3-adic rule for j = 2: 3 h_2(n) = N_2 - N_7 + N_22 (mod 3), where N_b(n) counts the b 3^a <= n | Known: proved in Lean in [sashwathsk2588/conjecture-proofs](https://github.com/sashwathsk2588/conjecture-proofs) (from 21 Dec 2026) (ThreeAdic.lean); the paper gives the data. Ours: Computed for n <= 20000 | [iterated-harmonic/padic.py](iterated-harmonic/padic.py) |
| 5-adic rule for j = 2: v_5(h_2(n)) = -2 exactly when 5 does not divide N_4(n) | Known: follows from the 5-adic law proved in Lean in [sashwathsk2588/conjecture-proofs](https://github.com/sashwathsk2588/conjecture-proofs) (from 21 Dec 2026) (PadicLaw.lean, Cert5.lean). Ours: Computed for n <= 20000, matches the paper's table | [iterated-harmonic/padic.py](iterated-harmonic/padic.py) |
| Longer window and density condition for j = 2: if p is good, h_2(n) is not an integer for p-1 <= n <= p r(p) - 1, where r(p) >= (1 - o(1)) log p is the least r with p dividing the numerator of H_r; hence (1 + delta) x/(log x)^2 good primes up to x would settle all large n. The density condition is open. Statements proposed by an AI model (OpenAI GPT-6.3 Astra); proved and tested separately | May be new; Proved (written, AI-checked; the window step also checked by Lean); Computed (windows of good primes <= 20000 cover n < 399,860,012) | [iterated-harmonic/long-window/](iterated-harmonic/long-window/) |

These two repositories are not refereed, and we have not checked their Lean code ourselves. We found them on
30 Dec 2026, after our own work was done; we keep ours as an independent check.

## Lebesgue's universal cover ([lebesgue/](lebesgue/))

| Result | Label | Where |
|---|---|---|
| The 0.8385 lower-bound certificate of R. Blanco Gomez (27 Dec 2026, doi:10.5281/zenodo.25687152, not refereed) passes our own verifier, written from its documents and not from its code: all 564 blocks and 59,356,789 leaves. All 7 planted faults are rejected. The cut-off and reduction lemmas are pen-and-paper | Known (their result); Computed (our independent check) | [lebesgue/README.md](lebesgue/README.md) |

## Square packing (11 and 17 unit squares)

| Result | Label | Where |
|---|---|---|
| The upper bounds in DeepMind formal-conjectures (side 3.877084 for 11 squares, 4.6756 for 17) have kernel-only Lean proofs in [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents); both cases were reported solved in 2026 with the old records (Trump 1979, Bidwell 1998) as the answer. We rebuilt their files (they check) and wrote our own proofs, which also check; ours add nothing new, so they are not published | Known | none |

## Misère Cram ([cram/](cram/))

Cram: players take turns placing a domino on an empty board; in misère play the last player to move loses.
g- is Conway's misère Grundy value (0 = second player wins).

| Result | Label | Where |
|---|---|---|
| Every published misère value up to 3x15, 4x9, 5x7 and 6x6 reproduced by solver A, and all but 3x13 to 3x15 by solver B | Known; Computed | [cram/README.md](cram/README.md) |
| Misère 5x8 has g- = 3 (first player wins). Solver A, two runs with different settings, and solver B, a separately written program with no shared code, agree | May be new (no published value found; Siegel 2013 not read); Computed | [cram/](cram/), [cram/LITERATURE.md](cram/LITERATURE.md) |
| Misère 6x7 has g- = 0 (second player wins). Solver A twice and solver B agree | May be new (no published value found; Siegel 2013 not read); Computed | [cram/](cram/) |
| Misère 4x10 has g- = 1 (first player wins). Solver A twice and solver B agree | May be new; Computed | [cram/](cram/) |
| Misère 4x11 has g- = 1 (first player wins). Solver A twice (move ordering on and off); one program only, not yet checked by solver B | May be new; Computed | [cram/](cram/) |

## What failed

Wrong turns are kept on purpose: [el/DEAD-ENDS.md](el/DEAD-ENDS.md) and the "Dead ends" section of
[iterated-harmonic/README.md](iterated-harmonic/README.md#dead-ends).
