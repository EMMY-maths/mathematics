import Mathlib

/-!
3/5 bound for Eswarathasan-Levine fibres: Lemma 1 (coprimality) and the algebraic link of Lemma 5.

f d = (X+1)(X+2)...(X+d), written as the product over j < d of (X - C (-(j+1))).

* logder: if x + j + 1 != 0 for all j < d, then f_d'(x) = f_d(x) * sum_{j<d} 1/(x+j+1), over any field.
* Lemma 1: for 1 <= d < e, f_d' and f_e' have no common complex root, so they are coprime in Q[X].
  Instead of Rolle we use: a root alpha of f_d' is not a root of f_d (f_d separable), so
  sum 1/(alpha+j+1) = 0; its imaginary part is -Im(alpha) * sum 1/|alpha+j+1|^2, so alpha is real;
  then alpha > -d (else every term < 0), and f_e'(alpha)/f_e(alpha) = sum_{d<=j<e} 1/(alpha+j+1) > 0.
* Link: in ZMod p, H(a+d) - H(a) = f_d'(a)/f_d(a) when a+1..a+d are nonzero mod p; so
  H a = H (a+d) = H (a+e) with a+e < p gives f_d'(a) = f_e'(a) = 0 in ZMod p.
-/

open Polynomial Finset

namespace ThreeFive

noncomputable def f (K : Type*) [Field K] (d : ℕ) : K[X] :=
  ∏ j ∈ range d, (X - C (-((j : K) + 1)))

lemma eval_f {K : Type*} [Field K] (d : ℕ) (x : K) :
    eval x (f K d) = ∏ j ∈ range d, (x + ((j : K) + 1)) := by
  simp only [f, eval_prod, eval_sub, eval_X, eval_C, sub_neg_eq_add]

/-- Logarithmic derivative of f_d. -/
theorem logder {K : Type*} [Field K] (d : ℕ) (x : K) (hx : ∀ j < d, x + ((j : K) + 1) ≠ 0) :
    eval x (derivative (f K d)) = eval x (f K d) * ∑ j ∈ range d, (x + ((j : K) + 1))⁻¹ := by
  induction d with
  | zero => simp [f]
  | succ d ih =>
    have ih' := ih (fun j hj => hx j (by omega))
    have hd := hx d (by omega)
    have hf : f K (d + 1) = f K d * (X - C (-((d : K) + 1))) := by
      simp [f, prod_range_succ]
    rw [hf, derivative_mul]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, derivative_sub, derivative_X,
      derivative_C, sub_zero, eval_one, sub_neg_eq_add, sum_range_succ, ih']
    have hy : (x + ((d : K) + 1)) * (x + ((d : K) + 1))⁻¹ = 1 := mul_inv_cancel₀ hd
    linear_combination (-(eval x (f K d))) * hy

/-- f is separable in characteristic zero (distinct roots -1, ..., -d). -/
lemma f_separable (K : Type*) [Field K] [CharZero K] (d : ℕ) : (f K d).Separable := by
  unfold f
  rw [separable_prod_X_sub_C_iff']
  intro x _ y _ h
  have : ((x : K) + 1) = (y : K) + 1 := neg_inj.1 h
  exact_mod_cast add_right_cancel this

/-- A root of f_d' is not a root of any of the factors x + j + 1, j < d. -/
lemma factors_ne_zero {K : Type*} [Field K] [CharZero K] (d : ℕ) (x : K)
    (hx : eval x (derivative (f K d)) = 0) : ∀ j < d, x + ((j : K) + 1) ≠ 0 := by
  have hfx : eval x (f K d) ≠ 0 := by
    intro h0
    have := (f_separable K d).aeval_derivative_ne_zero (x := x) (by simpa [aeval_def, eval₂_eq_eval_map] using h0)
    exact this (by simpa [aeval_def, eval₂_eq_eval_map] using hx)
  rw [eval_f] at hfx
  intro j hj
  exact (prod_ne_zero_iff.1 hfx) j (mem_range.2 hj)

/-- Real core of Lemma 1. -/
lemma real_core (d e : ℕ) (hd : 1 ≤ d) (hde : d < e) (t : ℝ) (hne : ∀ j < d, t + ((j : ℝ) + 1) ≠ 0)
    (hsum : ∑ j ∈ range d, (t + ((j : ℝ) + 1))⁻¹ = 0) :
    (∀ j < e, t + ((j : ℝ) + 1) ≠ 0) ∧ 0 < ∑ j ∈ Ico d e, (t + ((j : ℝ) + 1))⁻¹ := by
  have hpos : 0 < t + d := by
    by_contra hle
    push Not at hle
    have hneg : ∀ j ∈ range d, (t + ((j : ℝ) + 1))⁻¹ < 0 := by
      intro j hj
      have hj' : (j : ℝ) + 1 ≤ d := by exact_mod_cast mem_range.1 hj
      have hlt : t + ((j : ℝ) + 1) < 0 := by
        rcases lt_or_eq_of_le (show t + ((j : ℝ) + 1) ≤ 0 by linarith) with h | h
        · exact h
        · exact absurd h (hne j (mem_range.1 hj))
      exact inv_lt_zero.2 hlt
    have := sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) hneg
    simp at this
    linarith
  have hbig : ∀ j : ℕ, d ≤ j → 0 < t + ((j : ℝ) + 1) := by
    intro j hj
    have : (d : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  refine ⟨fun j hj => ?_, ?_⟩
  · by_cases h : j < d
    · exact hne j h
    · exact ne_of_gt (hbig j (by omega))
  · apply sum_pos
    · intro j hj
      exact inv_pos.2 (hbig j (mem_Ico.1 hj).1)
    · exact nonempty_Ico.2 hde

/-- Lemma 1 over C: for 1 <= d < e, f_d' and f_e' have no common complex root. -/
theorem lemma1_C (d e : ℕ) (hd : 1 ≤ d) (hde : d < e) (α : ℂ)
    (hα : eval α (derivative (f ℂ d)) = 0) : eval α (derivative (f ℂ e)) ≠ 0 := by
  have hne := factors_ne_zero d α hα
  have hfd : eval α (f ℂ d) ≠ 0 := by
    rw [eval_f]; exact prod_ne_zero_iff.2 (fun j hj => hne j (mem_range.1 hj))
  have hS : ∑ j ∈ range d, (α + ((j : ℂ) + 1))⁻¹ = 0 := by
    rw [logder d α hne] at hα
    exact (mul_eq_zero.1 hα).resolve_left hfd
  -- the imaginary part of the sum is -Im(α) * (positive), so α is real
  have key : (∑ j ∈ range d, (α + ((j : ℂ) + 1))⁻¹).im
      = -α.im * ∑ j ∈ range d, (Complex.normSq (α + ((j : ℂ) + 1)))⁻¹ := by
    rw [Complex.im_sum, mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [Complex.inv_im]
    simp [div_eq_mul_inv]
  have hpos : 0 < ∑ j ∈ range d, (Complex.normSq (α + ((j : ℂ) + 1)))⁻¹ := by
    apply sum_pos
    · intro j hj
      exact inv_pos.2 (Complex.normSq_pos.2 (hne j (mem_range.1 hj)))
    · exact nonempty_range_iff.2 (by omega)
  have him : α.im = 0 := by
    rw [hS, Complex.zero_im] at key
    have := mul_eq_zero.1 key.symm
    rcases this with h | h
    · linarith
    · linarith
  set t := α.re
  have hαt : α = (t : ℂ) := Complex.ext (by simp [t]) (by simp [him])
  have hc : ∀ j : ℕ, (t : ℂ) + ((j : ℂ) + 1) = ((t + ((j : ℝ) + 1) : ℝ) : ℂ) := by
    intro j; push_cast; ring
  have hneR : ∀ j < d, t + ((j : ℝ) + 1) ≠ 0 := by
    intro j hj h0
    apply hne j hj
    rw [hαt, hc j, h0, Complex.ofReal_zero]
  have hsumR : ∑ j ∈ range d, (t + ((j : ℝ) + 1))⁻¹ = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero, ← hS, hαt]
    refine sum_congr rfl (fun j _ => ?_)
    rw [hc j, Complex.ofReal_inv]
  obtain ⟨hneE, hposE⟩ := real_core d e hd hde t hneR hsumR
  have hneEC : ∀ j < e, α + ((j : ℂ) + 1) ≠ 0 := by
    intro j hj
    rw [hαt, hc j]
    exact Complex.ofReal_ne_zero.2 (hneE j hj)
  have hfe : eval α (f ℂ e) ≠ 0 := by
    rw [eval_f]; exact prod_ne_zero_iff.2 (fun j hj => hneEC j (mem_range.1 hj))
  rw [logder e α hneEC, ← sum_range_add_sum_Ico _ hde.le, hS, zero_add]
  refine mul_ne_zero hfe ?_
  have : ∑ j ∈ Ico d e, (α + ((j : ℂ) + 1))⁻¹ = ((∑ j ∈ Ico d e, (t + ((j : ℝ) + 1))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [hαt, hc j, Complex.ofReal_inv]
  rw [this]
  exact Complex.ofReal_ne_zero.2 (ne_of_gt hposE)

lemma map_f (n : ℕ) : map (algebraMap ℚ ℂ) (f ℚ n) = f ℂ n := by
  simp [f, Polynomial.map_prod]

/-- Lemma 1: for 1 <= d < e, f_d' and f_e' are coprime in Q[X]. -/
theorem lemma1 (d e : ℕ) (hd : 1 ≤ d) (hde : d < e) :
    IsCoprime (derivative (f ℚ d)) (derivative (f ℚ e)) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro a
  have hm : ∀ n, aeval a (derivative (f ℚ n)) = eval a (derivative (f ℂ n)) := by
    intro n; rw [aeval_def, eval₂_eq_eval_map, ← derivative_map, map_f]
  rw [hm, hm]
  by_cases h : eval a (derivative (f ℂ d)) = 0
  · exact Or.inr (lemma1_C d e hd hde a h)
  · exact Or.inl h

/-! ## Algebraic link in ZMod p -/

/-- Harmonic number H_a = sum_{i < a} 1/(i+1) in ZMod p. -/
def Hp (p : ℕ) (a : ℕ) : ZMod p := ∑ i ∈ range a, (((i + 1 : ℕ) : ZMod p))⁻¹

lemma Hp_diff (p a d : ℕ) :
    Hp p (a + d) - Hp p a = ∑ j ∈ range d, ((a : ZMod p) + ((j : ZMod p) + 1))⁻¹ := by
  unfold Hp
  rw [sum_range_add, add_sub_cancel_left]
  refine sum_congr rfl (fun j _ => ?_)
  push_cast; ring_nf

/-- H_{a+d} - H_a = f_d'(a) / f_d(a) in ZMod p, when a+1, ..., a+d are nonzero mod p. -/
theorem link (p : ℕ) [Fact p.Prime] (a d : ℕ)
    (hne : ∀ j < d, (a : ZMod p) + ((j : ZMod p) + 1) ≠ 0) :
    eval (a : ZMod p) (derivative (f (ZMod p) d))
      = eval (a : ZMod p) (f (ZMod p) d) * (Hp p (a + d) - Hp p a) := by
  rw [Hp_diff]; exact logder d _ hne

lemma ne_zero_of_lt (p : ℕ) [Fact p.Prime] (a e : ℕ) (hp : a + e < p) :
    ∀ j < e, (a : ZMod p) + ((j : ZMod p) + 1) ≠ 0 := by
  intro j hj h
  have h' : ((a + j + 1 : ℕ) : ZMod p) = 0 := by push_cast; rw [← h]; ring
  have := congrArg ZMod.val h'
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- Equal harmonic values at a, a+d, a+e (d <= e, a+e < p) give a common root a of f_d', f_e' mod p. -/
theorem common_root (p : ℕ) [Fact p.Prime] (a d e : ℕ) (hde : d ≤ e) (hp : a + e < p)
    (h1 : Hp p (a + d) = Hp p a) (h2 : Hp p (a + e) = Hp p a) :
    eval (a : ZMod p) (derivative (f (ZMod p) d)) = 0 ∧
    eval (a : ZMod p) (derivative (f (ZMod p) e)) = 0 := by
  constructor
  · rw [link p a d (ne_zero_of_lt p a d (by omega)), h1, sub_self, mul_zero]
  · rw [link p a e (ne_zero_of_lt p a e hp), h2, sub_self, mul_zero]

end ThreeFive
