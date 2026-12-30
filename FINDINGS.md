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
| "Twin" families: for 1 <= r <= p-1, T_n = sum_{k=0..n} 1/((p-1)k + r), and the members are the n with p dividing T_n. All 148 families for p = 3..31 are finite (138 without r = p-1, which is the classical J_p shifted by one). For p = 17..31 they hold 2,593 members in total, against a median of 25,998 in the coin-flip model | May be new; Computed (finiteness); Heuristic (model comparison) | [el/twins/](el/twins/), [el/out/twintree-small.txt](el/out/twintree-small.txt), [el/out/twintree2.txt](el/out/twintree2.txt) |
| Abstract descent lemma for twins: a level with no roots gives an empty family. That the real twin sums satisfy its hypothesis is a written argument, not in Lean | Proved (Lean) for the abstract lemma | [el/lean/ELTwinDescent.lean](el/lean/ELTwinDescent.lean) |
| Let M_p be the size of the largest fibre. For every fixed 0 < eps < 2/5, the number of primes p <= x with M_p > p^(3/5 + eps) is O(x^(1 - 5 eps)), so these primes have relative density 0. (Known bound for every p: M_p << p^(2/3), Sanna 2016, Wu-Chen 2017.) A first draft of the argument came from an AI model (OpenAI GPT-6.3 Astra); Claude re-derived it independently | May be new; Proved (written, AI-checked); its counting core Proved (Lean) | [el/rederive-3-5.md](el/rederive-3-5.md), [lean/ThreeFiveFinal.lean](lean/ThreeFiveFinal.lean) |
| M_p for all primes p < 3 x 10^6: the largest value is 22 | Computed | [el/bigtable.py](el/bigtable.py), [el/bigtable-3e6.txt](el/bigtable-3e6.txt) |
| 1381 is not an outlier: all 1,944 primes up to 16,843 have been tested (Carofiglio-Cherubini-Gambini 2025), and among that many one long family is expected. The depth statistics behind this left out four long trees (83, 397, 1093, 1277) and are being redone; see el/NOTES.md | Heuristic; incomplete | [el/levels.py](el/levels.py), [el/depth-run.txt](el/depth-run.txt) |

On the novelty of the 3/5 bound:
- zbMATH and the Google Scholar citation lists of Sanna 2016 and Wu-Chen 2017 were searched. MathSciNet was not.
- Bounding the number of exceptional primes by the p-adic valuations of resultants is a standard method (for
  example, in work of Shparlinski and coauthors). So at most its application to H_r may be new.
- The wider literature, including results for n! and other sequences, has not been searched.

Of its proof, the last two steps (the eps statement and the sum over dyadic ranges) are written proofs. The Lean
part is the non-asymptotic count `ThreeFive.final_count_D4`.

## Iterated harmonic numbers ([iterated-harmonic/](iterated-harmonic/))

h_1(n) = H_n and h_j(n) = sum_{k<=n} 1/(k h_{j-1}(k)). The conjecture is that h_j(n) is never an integer for n >= 2.

| Result | Label | Where |
|---|---|---|
| h_2(n) has an odd denominator for n <= 40, so a 2-adic proof fails for j = 2 | Known (the paper, to n = 27,477); Computed | [iterated-harmonic/scan.py](iterated-harmonic/scan.py) |
| h_3(12) has an odd denominator, so a purely 2-adic proof also fails for j = 3 | Known (the paper, n <= 2000); Computed | [iterated-harmonic/scan.py](iterated-harmonic/scan.py) |
| Reduction for j = 2: if every prime p >= 5 divides the denominator of h_2(p-1), then h_2(n) is never an integer for n >= 2 | May be new; Proved (written, AI-checked) | [iterated-harmonic/README.md](iterated-harmonic/README.md) |
| That condition holds for every prime 5 <= p <= 20000 (ties only at 11, 43, 1153, none cancelling) | Computed | [iterated-harmonic/witness.py](iterated-harmonic/witness.py) |
| h_2(n) is not an integer for any 2 <= n < 1.89 x 10^23 (the paper computed to n = 27,477) | May be new; Computed: Bertrand reduction; witness.py for n < 39,994; exact mod p^2 checks for p = 2,000,000,011 and 2,500,000,001; their windows certified with interval bounds | [iterated-harmonic/README.md](iterated-harmonic/README.md), [big.c](iterated-harmonic/big.c), [certify.py](iterated-harmonic/certify.py), [big-result.txt](iterated-harmonic/big-result.txt) |
| 3-adic rule for j = 2: 3 h_2(n) = N_2 - N_7 + N_22 (mod 3), where N_b(n) counts the b 3^a <= n | May be new (the paper gives only data); Computed for n <= 20000 | [iterated-harmonic/padic.py](iterated-harmonic/padic.py) |
| 5-adic rule for j = 2: v_5(h_2(n)) = -2 exactly when 5 does not divide N_4(n) | May be new; Computed for n <= 20000, matches the paper's table | [iterated-harmonic/padic.py](iterated-harmonic/padic.py) |

## What failed

Wrong turns are kept on purpose: [el/DEAD-ENDS.md](el/DEAD-ENDS.md) and the "Dead ends" section of
[iterated-harmonic/README.md](iterated-harmonic/README.md#dead-ends).
