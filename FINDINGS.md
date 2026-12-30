# Findings

Every row carries one of these labels:

- **Proved (Lean)**: the statement is checked by the Lean proof checker. Its `*Bad` twin, a deliberately wrong copy, is rejected.
- **Proved (written, AI-checked)**: a written proof, checked step by step by AI models (and by scripts where noted). No person has checked it, and it is not machine-checked.
- **Computed**: an exact computation, reproducible with the script named. It is evidence, not proof.
- **Known**: already in the literature. We rediscovered or re-checked it.
- **May be new**: not found in the sources we checked. That is not the same as new.

Nothing here is claimed as a discovery.

## Eswarathasan-Levine conjecture (`el/`)

For a prime p, J_p is the set of n with p dividing the numerator of H_n = 1 + 1/2 + ... + 1/n.
The conjecture (1991) is that J_p is finite for every p.

| Result | Label | Where |
|---|---|---|
| J_3 = {2, 7, 22} and J_5 = {4, 20, 24}, complete | Known (EL 1991); Proved (Lean) | `lean/ELSmall.lean` |
| {p-1, p^2-p, p^2-1} lies in J_p for every prime p >= 5 | Known (EL 1991); Proved (Lean), using inlined Wolstenholme proofs | `lean/ELThree.lean` |
| Step congruence H*(pm+r) = H(r) - p m H2(r) (mod p^2), for every prime, given Wolstenholme's congruences | May be new as stated; Proved (Lean) | `lean/ELStep.lean` |
| Family trees for 7, 11, 83, 127 and others rebuilt; they match Boyd 1994 and Carofiglio-Cherubini-Gambini 2025 | Known; Computed | `el/el.py`, `el/out/` |
| Boyd's table has wrong counts for 19, 47 and 59 (correct: 25, 24, 23) | Known (OEIS A092103, Alekseyev 2012) | `el/sweep.py` |
| Child-count rule and mirror pairing of children | Known (EL 1991, Thm 3.1 and eq. 5.8) | `el/state.py`, `el/pairs.py` |
| No memory between generations; position and hidden state independent (correlation -0.002 for p = 127) | Computed; supports the coin-flip model | `el/mix.py`, `el/multi.py` |
| "Twin" families (shifted sums sum 1/((p-1)k + r)) are all finite for p = 3..31 (177 families), and smaller than the coin-flip model predicts | May be new; Computed | `el/twins/` |
| Descent step for twins: a level with no roots gives an empty family | Proved (Lean) | `el/lean/ELTwinDescent.lean` |
| For almost all primes, every fibre {r < p : H_r = c mod p} has at most p^(3/5 + eps) elements (the known bound is p^(2/3)) | May be new; Proved (written, AI-checked), counting core Proved (Lean) | `el/rederive-3-5.md`, `lean/ThreeFive*.lean` |
| 1381 is not an outlier: one long family is expected among the primes tested | Computed | `el/levels.py`, `el/depth-run.txt` |

The 3/5 bound was checked against zbMATH and the Google Scholar citation lists of Sanna 2016 and Wu-Chen 2017.
MathSciNet has not been checked. The last two steps of that proof (the eps statement and the sum over dyadic
ranges) are written proofs, AI-checked. The Lean part is the non-asymptotic count `ThreeFive.final_count_D4`.

## Iterated harmonic numbers (`iterated-harmonic/`)

| Result | Label | Where |
|---|---|---|
| h_2(n) has an odd denominator for n <= 40, so a 2-adic proof fails for j = 2 | Known (the paper: n <= 40,000); Computed | `iterated-harmonic/scan.py` |
| h_3(12) has an odd denominator, so a purely 2-adic proof also fails for j = 3 | Known (the paper, n <= 2000); Computed | `iterated-harmonic/scan.py` |
| Reduction for j = 2: if every prime p >= 5 divides the denominator of h_2(p-1), then h_2(n) is never an integer for n >= 2 | May be new; Proved (written, AI-checked) | `iterated-harmonic/README.md` |
| That condition holds for every prime 5 <= p <= 20000 (ties only at 11, 43, 1153, none cancelling) | Computed | `iterated-harmonic/witness.py` |
| h_2(n) is not an integer for any 2 <= n < 1.89 x 10^23 (the paper computed to n = 27,477) | May be new; Computed (Bertrand reduction; witness.py for n < 39,994; exact mod p^2 for p = 2.0 and 2.5 x 10^9; one floating-point location with a wide margin) | `iterated-harmonic/README.md`, `big.c`, `big-result.txt` |
| 3-adic rule for j = 2: 3 h_2(n) = N_2 - N_7 + N_22 (mod 3), where N_b(n) counts the b 3^a <= n | May be new (the paper gives only data); Computed for n <= 20000 | `iterated-harmonic/padic.py` |
| 5-adic rule for j = 2: v_5(h_2(n)) = -2 exactly when 5 does not divide N_4(n) | May be new; Computed for n <= 20000, matches the paper's table | `iterated-harmonic/padic.py` |

## What failed

See `el/DEAD-ENDS.md`. Wrong turns are kept on purpose.
