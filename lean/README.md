# Lean proofs

Lean is a proof checker: it accepts a proof only if every step follows from the rules. A Lean proof checks only
the statement written in the file, so read the statement before trusting the claim.

Most proofs sit beside a `*Bad.lean` copy, altered so that the same proof must fail (a false statement, a flipped
sign, or a dropped case). The Bad copy failing shows that the checker really reads the statement.

All results come from one run, recorded in [check-result.txt](check-result.txt) by [check-all.sh](check-all.sh).
A good file passes when Lean exits 0 and `#print axioms` lists only propext, Classical.choice and Quot.sound,
which means no `sorry`. A Bad file passes its test when Lean exits non-zero.

| File | What it proves | Bad copy (what changed) |
|---|---|---|
| [ELSmall.lean](ELSmall.lean) | J_3 = {2, 7, 22} and J_5 = {4, 20, 24}, complete | ELSmallBad.lean (drops 22) |
| [ELStep.lean](ELStep.lean) | Step congruence H*(pm+r) = H(r) - p m H2(r) mod p^2, with Wolstenholme's congruences as hypotheses | ELStepBad.lean (one sign flipped) |
| [ELThree.lean](ELThree.lean) | {p-1, p^2-p, p^2-1} lies in J_p for p >= 5 (Eswarathasan-Levine 1991) | ELThreeBad.lean (p >= 3, false at 3) |
| [ThreeFiveFinal.lean](ThreeFiveFinal.lean) | Counting core of the 3/5 fibre bound, ending in `final_count_D4`. Self-contained | ThreeFiveFinalBad.lean (a height bound at line 796 made much stronger, and the final constant 120 changed to 1; not shown false, but the proof must fail) |
| [H2Window.lean](H2Window.lean) | Longer window for j = 2 (claim 1 of iterated-harmonic/long-window): for an odd prime p with v_p(h_2(p-1)) < 0, v_p(h_2(n)) = v_p(h_2(p-1)) for p-1 <= n <= p r(p) - 1, so h_2(n) is not an integer there; r(p) is defined with Nat.find and its existence is proved (Wolstenholme, inlined as in ELThree.lean). Run separately: [../iterated-harmonic/long-window/lean-result.txt](../iterated-harmonic/long-window/lean-result.txt) | H2WindowBad.lean (window one longer; the proof must fail) |
| [../el/lean/ELTwinDescent.lean](../el/lean/ELTwinDescent.lean) | Twin families, abstract descent lemma: no roots means an empty family | ../el/lean/ELTwinDescentBad.lean (hypothesis par n < n weakened to par n <= n) |

Earlier stages of the 3/5 work, kept to show the route; `ThreeFiveFinal.lean` contains everything they prove:
ThreeFive.lean (with ThreeFiveBad.lean, two short false statements), ThreeFiveComb.lean and ThreeFivePoly.lean (helper
stages with no axiom lines), ThreeFiveRes.lean and ThreeFiveRes1.lean (with ThreeFiveResBad.lean).
`three_body.lean` is not a standalone file; `build_three.py` uses it.

FormalConjectures already marks `eswarathasan_levine_three_elements_subset` (the ELThree statement) as solved and
links an earlier formal proof. Ours was written independently. The set `S p` in `three_body.lean` is FC's
`harmonicNumDivisibleSet`.

## Licence of the inlined code

ELThree.lean, ELThreeBad.lean, H2Window.lean and H2WindowBad.lean inline the Wolstenholme proofs from
github.com/fahad-96/wolstenholme-zolotarev (commit bec02d3023b5ebb2e6c1aaed75c5c72a2e594a90) under the Apache-2.0
licence ([LICENSE-wolstenholme-Apache-2.0](LICENSE-wolstenholme-Apache-2.0)). `build_three.py` builds them from those
sources, `gen_small.py` and `three_body.lean`, and adds a change note at the top.

## Check them yourself

1. Clone https://github.com/google-deepmind/formal-conjectures and check out commit
   017f9f77ee753c7a00de0171c9f73a19832b4e89. Its `lean-toolchain` is leanprover/lean4:v4.36.0, and it pins Mathlib.
2. In that folder run `lake exe cache get`.
3. Still in that folder run `sh /path/to/this/repo/lean/check-all.sh /path/to/this/repo`.

One file takes from seconds to a few minutes.
