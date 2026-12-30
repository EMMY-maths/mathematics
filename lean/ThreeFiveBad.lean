import Mathlib

/-! Self-test: deliberately false statements. This file MUST fail to check. -/

open Polynomial Finset

-- False: Lemma 1 with d = e (a polynomial with a root is not coprime to itself).
-- f_2 = (X+1)(X+2), f_2' = 2X + 3.
theorem bad_coprime_self : IsCoprime (2 * X + 3 : ℚ[X]) (2 * X + 3) := by
  simp

-- False: the triple-diameter sum bound with N in place of 2N (points 0, 1, 2, 3 in [0, 3]: sum is 4).
theorem bad_diam : ∑ i ∈ range 2, (([0, 1, 2, 3] : List ℕ).getD (i + 2) 0 - ([0, 1, 2, 3] : List ℕ).getD i 0) ≤ 3 := by
  decide
