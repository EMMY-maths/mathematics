# Lean proofs

Each proof sits beside a deliberately wrong copy (`*Bad.lean`). The wrong copy must fail to check. That shows
the checker is really reading the statement, not passing it unseen. Results are in the `*-result.txt` files.
A file passes when Lean exits 0 and `#print axioms` lists only propext, Classical.choice and Quot.sound,
which means no `sorry`.

| File | What it proves | Wrong copy | Result |
|---|---|---|---|
| ELSmall.lean | J_3 = {2, 7, 22} and J_5 = {4, 20, 24}, complete | ELSmallBad.lean (drops 22) | elsmall-result.txt |
| ELStep.lean | Step congruence H*(pm+r) = H(r) - p m H2(r) mod p^2, assuming Wolstenholme | ELStepBad.lean (one sign flipped) | elstep-result.txt |
| ELThree.lean | {p-1, p^2-p, p^2-1} lies in J_p for p >= 5 (Eswarathasan-Levine 1991) | ELThreeBad.lean (p >= 3, false at 3) | elthree-result.txt |
| ThreeFive*.lean | Counting core of the 3/5 fibre bound, up to `final_count_D4` | ThreeFiveBad, ThreeFiveResBad, ThreeFiveFinalBad | threefive-result.txt |
| ../el/lean/ELTwinDescent.lean | Twin families: no roots means an empty family | ELTwinDescentBad.lean | ../el/lean/eltwin-result.txt |

ELThree.lean and ELThreeBad.lean inline the Wolstenholme proofs from github.com/fahad-96 under the Apache-2.0
licence (`LICENSE-wolstenholme-Apache-2.0`). `build_three.py` builds them from those sources, `gen_small.py` and
`three_body.lean`. Checked with Lean 4 and Mathlib as pinned by google-deepmind/formal-conjectures.
