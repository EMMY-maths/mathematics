import Mathlib

/-!
3/5 bound for Eswarathasan-Levine fibres, Lemma 5, combinatorial part (write-up: el/rederive-3-5.md).

Sorted points r 0 < r 1 < ... < r (M-1) in [0, N]:
* the sum of the M-2 consecutive-triple diameters r (i+2) - r i is at most 2N;
* hence (D+1) * (number of triples with diameter > D) <= 2N;
* finite-set form: for S a finite set in [0, N] with |S| = M >= 2,
    M <= 2 + #wide + #W,  (D+1) * #wide <= 2N,
  where W is the set of a in S with a+d, a+e in S for some 0 < d < e <= D
  (a narrow triple (a, a+d, a+e) is determined by its first point a: injectivity).
-/

open Finset

namespace ThreeFive

/-- Telescoping: sum of the first m triple diameters plus r 0 + r 1 equals r m + r (m+1). -/
lemma diam_telescope (r : ℕ → ℕ) (M : ℕ) (hr : ∀ i, i + 1 < M → r i < r (i + 1)) :
    ∀ m, m + 2 ≤ M → (∑ i ∈ range m, (r (i + 2) - r i)) + r 0 + r 1 = r m + r (m + 1) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have h1 := hr m (by omega)
    have h2 : r (m + 1) < r (m + 2) := hr (m + 1) (by omega)
    rw [sum_range_succ]
    show (∑ i ∈ range m, (r (i + 2) - r i)) + (r (m + 2) - r m) + r 0 + r 1 = r (m + 1) + r (m + 2)
    have := ih (by omega)
    omega

/-- The sum of the M-2 consecutive-triple diameters is at most 2N. -/
theorem diam_sum_le (r : ℕ → ℕ) (M N : ℕ) (hr : ∀ i, i + 1 < M → r i < r (i + 1))
    (hN : ∀ i, i < M → r i ≤ N) :
    ∑ i ∈ range (M - 2), (r (i + 2) - r i) ≤ 2 * N := by
  by_cases hM : 2 ≤ M
  · have h := diam_telescope r M hr (M - 2) (by omega)
    have a1 := hN (M - 2) (by omega)
    have a2 := hN (M - 2 + 1) (by omega)
    omega
  · have : M - 2 = 0 := by omega
    simp [this]

/-- Fewer than 2N/D wide triples: (D+1) * #{i < M-2 : r (i+2) - r i > D} <= 2N. -/
theorem wide_count (r : ℕ → ℕ) (M N D : ℕ) (hr : ∀ i, i + 1 < M → r i < r (i + 1))
    (hN : ∀ i, i < M → r i ≤ N) :
    (D + 1) * ((range (M - 2)).filter (fun i => D < r (i + 2) - r i)).card ≤ 2 * N := by
  set F := (range (M - 2)).filter (fun i => D < r (i + 2) - r i)
  have h1 : F.card • (D + 1) ≤ ∑ i ∈ F, (r (i + 2) - r i) :=
    card_nsmul_le_sum F _ (D + 1) (fun i hi => by
      have := (mem_filter.1 hi).2; omega)
  have h2 : ∑ i ∈ F, (r (i + 2) - r i) ≤ ∑ i ∈ range (M - 2), (r (i + 2) - r i) :=
    sum_le_sum_of_subset (filter_subset _ _)
  have h3 := diam_sum_le r M N hr hN
  rw [smul_eq_mul] at h1
  calc (D + 1) * F.card = F.card * (D + 1) := by ring
    _ ≤ 2 * N := by omega

/-- Witnesses: points a of S starting a narrow triple (a, a+d, a+e), 0 < d < e <= D. -/
def W (S : Finset ℕ) (D : ℕ) : Finset ℕ :=
  S.filter (fun a => ∃ d ∈ range (D + 1), ∃ e ∈ range (D + 1), 0 < d ∧ d < e ∧ a + d ∈ S ∧ a + e ∈ S)

/-- The sorted enumeration of S, extended by 0 past the end. -/
noncomputable def sorted (S : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < S.card then S.orderEmbOfFin rfl ⟨i, h⟩ else 0

lemma sorted_mem (S : Finset ℕ) {i : ℕ} (h : i < S.card) : sorted S i ∈ S := by
  unfold sorted; rw [dif_pos h]; exact S.orderEmbOfFin_mem rfl _

lemma sorted_lt (S : Finset ℕ) {i j : ℕ} (hij : i < j) (hj : j < S.card) :
    sorted S i < sorted S j := by
  unfold sorted
  rw [dif_pos (lt_trans hij hj), dif_pos hj]
  exact (S.orderEmbOfFin rfl).strictMono (show (⟨i, _⟩ : Fin S.card) < ⟨j, hj⟩ from hij)

/-- Lemma 5, combinatorial part, for a finite set S in [0, N] with |S| >= 2. -/
theorem lemma5_comb (S : Finset ℕ) (N D : ℕ) (hS : ∀ x ∈ S, x ≤ N) (h2 : 2 ≤ S.card) :
    ∃ wide : ℕ, (D + 1) * wide ≤ 2 * N ∧ S.card ≤ 2 + wide + (W S D).card := by
  set M := S.card
  set r := sorted S
  have hr : ∀ i, i + 1 < M → r i < r (i + 1) := fun i h => sorted_lt S (by omega) h
  have hN : ∀ i, i < M → r i ≤ N := fun i h => hS _ (sorted_mem S h)
  set F := (range (M - 2)).filter (fun i => D < r (i + 2) - r i)
  set G := (range (M - 2)).filter (fun i => ¬ D < r (i + 2) - r i)
  refine ⟨F.card, wide_count r M N D hr hN, ?_⟩
  have hsplit : F.card + G.card = M - 2 := by
    rw [card_filter_add_card_filter_not, card_range]
  -- each narrow triple index i gives the witness r i; i ↦ r i is injective on indices < M
  have hG : G.card ≤ (W S D).card := by
    apply card_le_card_of_injOn r
    · intro i hi
      have hi' := mem_filter.1 hi
      have hiM : i < M - 2 := mem_range.1 hi'.1
      have a01 := hr i (by omega)
      have a12 : r (i + 1) < r (i + 2) := hr (i + 1) (by omega)
      have hnar := hi'.2
      refine mem_filter.2 ⟨sorted_mem S (by omega), r (i + 1) - r i, ?_, r (i + 2) - r i, ?_, ?_, ?_, ?_, ?_⟩
      · rw [mem_range]; omega
      · rw [mem_range]; omega
      · omega
      · omega
      · have : r i + (r (i + 1) - r i) = r (i + 1) := by omega
        rw [this]; exact sorted_mem S (by omega)
      · have : r i + (r (i + 2) - r i) = r (i + 2) := by omega
        rw [this]; exact sorted_mem S (by omega)
    · intro i hi j hj hij
      have hiM : i < M - 2 := mem_range.1 (mem_filter.1 hi).1
      have hjM : j < M - 2 := mem_range.1 (mem_filter.1 hj).1
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact absurd hij (ne_of_lt (sorted_lt S h (by omega)))
      · exact absurd hij (ne_of_gt (sorted_lt S h (by omega)))
  omega

end ThreeFive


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

/-! ## Lemma 5, assembled: a fibre of the harmonic map mod p -/

namespace ThreeFive

open Polynomial Finset

/-- a starts a common root of f_d', f_e' mod p for some 0 < d < e <= D. -/
def RootWit (p : ℕ) [Fact p.Prime] (D a : ℕ) : Prop :=
  ∃ d ∈ range (D + 1), ∃ e ∈ range (D + 1), 0 < d ∧ d < e ∧
    eval (a : ZMod p) (derivative (f (ZMod p) d)) = 0 ∧
    eval (a : ZMod p) (derivative (f (ZMod p) e)) = 0

noncomputable instance (p : ℕ) [Fact p.Prime] (D : ℕ) : DecidablePred (RootWit p D) :=
  Classical.decPred _

/-- Lemma 5: if S in [0, p-1], |S| >= 2, is a fibre (all H_x equal mod p), then
|S| <= 2 + wide + #{a in S : f_d'(a) = f_e'(a) = 0 mod p for some 0 < d < e <= D},
with (D+1) * wide <= 2(p-1). -/
theorem lemma5 (p : ℕ) [Fact p.Prime] (S : Finset ℕ) (D : ℕ) (hS : ∀ x ∈ S, x < p)
    (h2 : 2 ≤ S.card) (hfib : ∀ x ∈ S, ∀ y ∈ S, Hp p x = Hp p y) :
    ∃ wide : ℕ, (D + 1) * wide ≤ 2 * (p - 1) ∧
      S.card ≤ 2 + wide + (S.filter (RootWit p D)).card := by
  obtain ⟨w, hw, hc⟩ := lemma5_comb S (p - 1) D (fun x hx => by have := hS x hx; omega) h2
  refine ⟨w, hw, le_trans hc (Nat.add_le_add_left (card_le_card ?_) _)⟩
  intro a ha
  obtain ⟨haS, d, hd, e, he, h0, hde, had, hae⟩ := mem_filter.1 ha
  exact mem_filter.2 ⟨haS, d, hd, e, he, h0, hde,
    common_root p a d e hde.le (hS _ hae) (hfib _ had _ haS) (hfib _ hae _ haS)⟩

end ThreeFive



open Polynomial Finset Matrix

namespace ThreeFive

/-- Columns in S divisible by p force p^|S| to divide the determinant. -/
lemma det_dvd_of_cols {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (q : ℤ)
    (S : Finset ι) (hS : ∀ i, ∀ j ∈ S, q ∣ A i j) : q ^ S.card ∣ A.det := by
  set A' : Matrix ι ι ℤ := Matrix.of fun i j => if j ∈ S then A i j / q else A i j
  set d : ι → ℤ := fun j => if j ∈ S then q else 1
  have hA : A = A' * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    by_cases hj : j ∈ S
    · simp [A', d, hj, Int.ediv_mul_cancel (hS i j hj)]
    · simp [A', d, hj]
  have hd : (Matrix.diagonal d).det = q ^ S.card := by
    rw [Matrix.det_diagonal]
    simp only [d]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [hA, Matrix.det_mul, hd]
  exact dvd_mul_left _ _

/-- If the reduction of an integer matrix mod p kills t linearly independent vectors,
then p^t divides its determinant. -/
theorem det_dvd_of_ker {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ) [hp : Fact p.Prime]
    (M : Matrix ι ι ℤ) (t : ℕ) (v : Fin t → (ι → ZMod p)) (hv : LinearIndependent (ZMod p) v)
    (hker : ∀ k, (M.map (Int.cast : ℤ → ZMod p)) *ᵥ v k = 0) :
    (p : ℤ) ^ t ∣ M.det := by
  classical
  set K : Submodule (ZMod p) (ι → ZMod p) := Submodule.span (ZMod p) (Set.range v)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl K
  let bK : Module.Basis (Fin t) (ZMod p) K := Module.Basis.span hv
  let bC := Module.finBasis (ZMod p) C
  let b0 : Module.Basis (Fin t ⊕ Fin (Module.finrank (ZMod p) C)) (ZMod p) (ι → ZMod p) :=
    (bK.prod bC).map (Submodule.prodEquivOfIsCompl K C hC)
  have hcard : Fintype.card (Fin t ⊕ Fin (Module.finrank (ZMod p) C)) = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis b0, Module.finrank_fintype_fun_eq_card]
  let e := Fintype.equivOfCardEq hcard
  let b := b0.reindex e
  have hb_inl : ∀ k, b (e (Sum.inl k)) = v k := by
    intro k
    simp [b, b0, bK, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply]
    exact congrArg Subtype.val (Module.Basis.span_apply hv k)
  -- the basis matrix and its integer lift
  let Vb : Matrix ι ι (ZMod p) := Matrix.of fun i j => b j i
  let Vz : Matrix ι ι ℤ := Matrix.of fun i j => ((Vb i j).val : ℤ)
  have hVmap : Vz.map (Int.cast : ℤ → ZMod p) = Vb := by
    ext i j; simp [Vz]
  have hVdet : IsUnit Vb.det := by
    have h1 : (Pi.basisFun (ZMod p) ι).toMatrix b = Vb := by
      ext i j; simp [Vb, Module.Basis.toMatrix_apply]
    have := (Pi.basisFun (ZMod p) ι).isUnit_det b
    rwa [Module.Basis.det_apply, h1] at this
  have hVdet' : ¬ (p : ℤ) ∣ Vz.det := by
    intro h
    have h0 : ((Vz.det : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
    replace h0 : (Int.castRingHom (ZMod p)) Vz.det = 0 := h0
    rw [RingHom.map_det (Int.castRingHom (ZMod p))] at h0
    have : (Int.castRingHom (ZMod p)).mapMatrix Vz = Vb := hVmap
    rw [this] at h0
    exact hVdet.ne_zero h0
  -- columns e (inl k) of M * Vz are divisible by p
  set S : Finset ι := Finset.univ.image (fun k => e (Sum.inl k))
  have hScard : S.card = t := by
    rw [Finset.card_image_of_injective _ (fun a c h => Sum.inl_injective (e.injective h))]
    simp
  have hcol : ∀ i, ∀ j ∈ S, (p : ℤ) ∣ (M * Vz) i j := by
    intro i j hj
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hm : (((M * Vz) i (e (Sum.inl k)) : ℤ) : ZMod p)
        = ((M.map (Int.cast : ℤ → ZMod p)) * Vb) i (e (Sum.inl k)) := by
      rw [← hVmap, Matrix.mul_apply, Matrix.mul_apply]
      push_cast
      simp [Matrix.map_apply]
    rw [hm, Matrix.mul_apply]
    have := congrFun (hker k) i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp [Vb, hb_inl]
  have hdiv := det_dvd_of_cols (M * Vz) (p : ℤ) S hcol
  rw [hScard, Matrix.det_mul] at hdiv
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  have hcop : IsCoprime ((p : ℤ) ^ t) Vz.det :=
    IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpr).2 hVdet')
  exact hcop.dvd_of_dvd_mul_right hdiv


/-- Distinct common roots: the product of (X - a) over R divides both reductions. -/
lemma prod_dvd_of_roots {K : Type*} [Field K] (P : K[X]) (R : Finset K) (hR : ∀ a ∈ R, P.eval a = 0) :
    (R.val.map (fun a => X - C a)).prod ∣ P := by
  by_cases hP : P = 0
  · rw [hP]; exact dvd_zero _
  rw [Multiset.prod_X_sub_C_dvd_iff_le_roots hP, Multiset.le_iff_subset R.nodup]
  intro a ha
  exact (mem_roots hP).2 (hR a ha)

lemma mem_degreeLT_of_natDegree {K : Type*} [Field K] {P : K[X]} {k : ℕ} (h : P.natDegree < k) :
    P ∈ degreeLT K k := by
  rw [mem_degreeLT]
  exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h)

/-- Lemma 2 (divisibility form): if the reduction of F mod p is nonzero, and R is a set of t
distinct common roots of F and G mod p, then p^t divides Res(F, G). -/
theorem lemma2_dvd (p : ℕ) [hp : Fact p.Prime] (F G : ℤ[X])
    (hF : F.map (Int.castRingHom (ZMod p)) ≠ 0) (R : Finset (ZMod p))
    (hR : ∀ a ∈ R, (F.map (Int.castRingHom (ZMod p))).eval a = 0 ∧
      (G.map (Int.castRingHom (ZMod p))).eval a = 0) :
    (p : ℤ) ^ R.card ∣ resultant F G := by
  classical
  set φ := Int.castRingHom (ZMod p)
  set Fb := F.map φ
  set Gb := G.map φ
  set m := F.natDegree
  set n := G.natDegree
  set t := R.card
  set h : (ZMod p)[X] := (R.val.map (fun a => X - C a)).prod
  have hmon : h.Monic := monic_multiset_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
  have hdeg : h.natDegree = t := by
    rw [natDegree_multiset_prod_X_sub_C_eq_card]; rfl
  obtain ⟨F1, hF1⟩ := prod_dvd_of_roots Fb R (fun a ha => (hR a ha).1)
  obtain ⟨G1, hG1⟩ := prod_dvd_of_roots Gb R (fun a ha => (hR a ha).2)
  have hF1ne : F1 ≠ 0 := by rintro rfl; exact hF (by rw [hF1, mul_zero])
  have hfm : Fb.natDegree ≤ m := natDegree_map_le
  have hgn : Gb.natDegree ≤ n := natDegree_map_le
  have hF1deg : F1.natDegree + t ≤ m := by
    have := natDegree_mul hmon.ne_zero hF1ne
    rw [← hF1, hdeg] at this; omega
  have hG1deg : G1 ≠ 0 → G1.natDegree + t ≤ n := by
    intro hG1ne
    have := natDegree_mul hmon.ne_zero hG1ne
    rw [← hG1, hdeg] at this; omega
  -- kernel elements (X^i F1, -X^i G1), i < t
  have hmemF : ∀ i : Fin t, X ^ (i : ℕ) * F1 ∈ degreeLT (ZMod p) m := by
    intro i
    apply mem_degreeLT_of_natDegree
    calc (X ^ (i : ℕ) * F1).natDegree ≤ (X ^ (i : ℕ) : (ZMod p)[X]).natDegree + F1.natDegree :=
          natDegree_mul_le
      _ ≤ (i : ℕ) + F1.natDegree := by gcongr; exact natDegree_X_pow_le _
      _ < m := by have := i.2; omega
  have hmemG : ∀ i : Fin t, -(X ^ (i : ℕ) * G1) ∈ degreeLT (ZMod p) n := by
    intro i
    by_cases hG1ne : G1 = 0
    · rw [hG1ne, mul_zero, neg_zero]; exact Submodule.zero_mem _
    apply Submodule.neg_mem
    apply mem_degreeLT_of_natDegree
    have := hG1deg hG1ne
    calc (X ^ (i : ℕ) * G1).natDegree ≤ (X ^ (i : ℕ) : (ZMod p)[X]).natDegree + G1.natDegree :=
          natDegree_mul_le
      _ ≤ (i : ℕ) + G1.natDegree := by gcongr; exact natDegree_X_pow_le _
      _ < n := by have := i.2; omega
  let x : Fin t → (ZMod p)[X]_m × (ZMod p)[X]_n := fun i => (⟨_, hmemF i⟩, ⟨_, hmemG i⟩)
  have hx0 : ∀ i, sylvesterMap Fb Gb hfm hgn (x i) = 0 := by
    intro i
    ext1
    simp only [sylvesterMap_apply_coe, x, ZeroMemClass.coe_zero]
    rw [hF1, hG1]; ring
  have hxli : LinearIndependent (ZMod p) x := by
    let l : (ZMod p)[X]_m × (ZMod p)[X]_n →ₗ[ZMod p] (ZMod p)[X] :=
      (degreeLT (ZMod p) m).subtype ∘ₗ LinearMap.fst _ _ _
    apply LinearIndependent.of_comp l
    have hmono : LinearIndependent (ZMod p) (fun i : Fin t => (X ^ (i : ℕ) : (ZMod p)[X])) := by
      have := (basisMonomials (ZMod p)).linearIndependent.comp _ (Fin.val_injective (n := t))
      convert this using 1
      ext1 i; simp [coe_basisMonomials, X_pow_eq_monomial]
    have hker : LinearMap.ker (LinearMap.mulRight (ZMod p) F1) = ⊥ :=
      LinearMap.ker_eq_bot.2 (mul_left_injective₀ hF1ne)
    convert hmono.map' _ hker using 1
    ext1 i; simp [l, x]
  set b₁ := ((degreeLT.basis (ZMod p) m).prod (degreeLT.basis (ZMod p) n)).reindex finSumFinEquiv
  set b₂ := degreeLT.basis (ZMod p) (m + n)
  let v : Fin t → (Fin (m + n) → ZMod p) := fun i => b₁.repr (x i)
  have hvli : LinearIndependent (ZMod p) v :=
    hxli.map' b₁.equivFun.toLinearMap (LinearEquiv.ker _)
  have hres : resultant F G = (sylvester F G m n).det := rfl
  rw [hres]
  apply det_dvd_of_ker p (sylvester F G m n) t v hvli
  intro k
  have hmat : (sylvester F G m n).map (Int.cast : ℤ → ZMod p) = sylvester Fb Gb m n := by
    rw [sylvester_map_map]; rfl
  rw [hmat, ← toMatrix_sylvesterMap' Fb Gb hfm hgn]
  show _ *ᵥ ⇑(b₁.repr (x k)) = 0
  rw [LinearMap.toMatrix_mulVec_repr, hx0, map_zero]
  rfl

end ThreeFive


/-! ## Integer f_d, nonvanishing resultant (B), valuation form of Lemma 2, and the prime sum (C) -/

namespace ThreeFive

open Polynomial Finset

/-- f_d = (X+1)...(X+d) over the integers. -/
noncomputable def fZ (d : ℕ) : ℤ[X] := ∏ j ∈ range d, (X - C (-((j : ℤ) + 1)))

lemma map_fZ (K : Type*) [Field K] (d : ℕ) : (fZ d).map (Int.castRingHom K) = f K d := by
  simp [fZ, f, Polynomial.map_prod]

lemma map_dfZ (K : Type*) [Field K] (d : ℕ) :
    (derivative (fZ d)).map (Int.castRingHom K) = derivative (f K d) := by
  rw [← derivative_map, map_fZ]

lemma f_monic (K : Type*) [Field K] (d : ℕ) : (f K d).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

lemma f_natDegree (K : Type*) [Field K] (d : ℕ) : (f K d).natDegree = d := by
  unfold f
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]

lemma coeff_df (K : Type*) [Field K] (d : ℕ) (hd : 0 < d) :
    (derivative (f K d)).coeff (d - 1) = d := by
  have hc : (f K d).coeff d = 1 := by
    have := (f_monic K d).coeff_natDegree
    rwa [f_natDegree] at this
  rw [coeff_derivative, Nat.sub_add_cancel hd, hc, one_mul, Nat.cast_sub (by omega : 1 ≤ d)]
  simp

/-- For 0 < d < p, f_d' is nonzero mod p (its leading coefficient is d). -/
lemma dfZ_mod_ne (p : ℕ) [hp : Fact p.Prime] (d : ℕ) (hd : 0 < d) (hdp : d < p) :
    (derivative (fZ d)).map (Int.castRingHom (ZMod p)) ≠ 0 := by
  rw [map_dfZ]
  intro h
  have := coeff_df (ZMod p) d hd
  rw [h, coeff_zero] at this
  have h2 := (CharP.cast_eq_zero_iff (ZMod p) p d).1 this.symm
  exact absurd (Nat.le_of_dvd hd h2) (by omega)

/-- B: for 1 <= d < e the integer resultant Res(f_d', f_e') is nonzero. -/
theorem res_ne_zero (d e : ℕ) (hd : 1 ≤ d) (hde : d < e) :
    resultant (derivative (fZ d)) (derivative (fZ e)) ≠ 0 := by
  intro h
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have := resultant_map_map (derivative (fZ d)) (derivative (fZ e))
    (derivative (fZ d)).natDegree (derivative (fZ e)).natDegree (Int.castRingHom ℚ)
  rw [h, map_zero] at this
  rw [← natDegree_map_eq_of_injective hinj (derivative (fZ d)),
    ← natDegree_map_eq_of_injective hinj (derivative (fZ e)), map_dfZ, map_dfZ] at this
  exact resultant_ne_zero _ _ (lemma1 d e hd hde) this

/-- Lemma 2 (valuation form): #common roots of F, G mod p <= v_p(Res(F, G)) when Res != 0
and F mod p is nonzero (e.g. the leading coefficient of F is not divisible by p). -/
theorem lemma2 (p : ℕ) [hp : Fact p.Prime] (F G : ℤ[X])
    (hF : F.map (Int.castRingHom (ZMod p)) ≠ 0) (hRes : resultant F G ≠ 0) :
    ((univ : Finset (ZMod p)).filter (fun a => (F.map (Int.castRingHom (ZMod p))).eval a = 0 ∧
      (G.map (Int.castRingHom (ZMod p))).eval a = 0)).card
      ≤ (resultant F G).natAbs.factorization p := by
  set R := (univ : Finset (ZMod p)).filter (fun a => (F.map (Int.castRingHom (ZMod p))).eval a = 0 ∧
      (G.map (Int.castRingHom (ZMod p))).eval a = 0)
  have h := lemma2_dvd p F G hF R (fun a ha => (mem_filter.1 ha).2)
  have h' := Int.natAbs_dvd_natAbs.2 h
  rw [Int.natAbs_pow, Int.natAbs_natCast] at h'
  exact (hp.out.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.2 hRes)).1 h'

/-- sum over any finite set of p of v_p(N) log p is at most log N. -/
lemma sum_factorization_log_le (N : ℕ) (s : Finset ℕ) :
    ∑ p ∈ s, (N.factorization p : ℝ) * Real.log p ≤ Real.log N := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  calc ∑ p ∈ s, (N.factorization p : ℝ) * Real.log p
      ≤ ∑ p ∈ s ∪ N.factorization.support, (N.factorization p : ℝ) * Real.log p :=
        sum_le_sum_of_subset_of_nonneg subset_union_left
          (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
    _ = ∑ p ∈ N.factorization.support, (N.factorization p : ℝ) * Real.log p := by
        refine (sum_subset subset_union_right (fun p _ hp => ?_)).symm
        rw [Finsupp.mem_support_iff, not_not] at hp
        simp [hp]

/-- Pairs (d, e) with 0 < d < e <= D. -/
def pairs (D : ℕ) : Finset (ℕ × ℕ) :=
  ((range (D + 1)) ×ˢ (range (D + 1))).filter (fun de => 0 < de.1 ∧ de.1 < de.2)

/-- Common roots a in [0, p) of f_d', f_e' mod p. -/
noncomputable def rootsN (p d e : ℕ) : Finset ℕ :=
  (range p).filter (fun a =>
    ((derivative (fZ d)).map (Int.castRingHom (ZMod p))).eval (a : ZMod p) = 0 ∧
    ((derivative (fZ e)).map (Int.castRingHom (ZMod p))).eval (a : ZMod p) = 0)

/-- T_p(D): common roots mod p counted over all pairs 0 < d < e <= D. -/
noncomputable def T (p D : ℕ) : ℕ := ∑ de ∈ pairs D, (rootsN p de.1 de.2).card

/-- Res(f_d', f_e') over the integers. -/
noncomputable def Res (de : ℕ × ℕ) : ℤ := resultant (derivative (fZ de.1)) (derivative (fZ de.2))

lemma rootsN_le (p : ℕ) [hp : Fact p.Prime] (d e : ℕ) (hd : 0 < d) (hde : d < e) (hdp : d < p) :
    (rootsN p d e).card ≤ (Res (d, e)).natAbs.factorization p := by
  classical
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod p)) (rootsN p d e) := by
    intro a ha b hb hab
    have ha' := mem_range.1 (mem_filter.1 ha).1
    have hb' := mem_range.1 (mem_filter.1 hb).1
    have := congrArg ZMod.val hab
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at this
    exact this
  rw [← card_image_of_injOn hinj]
  refine le_trans (card_le_card ?_) (lemma2 p _ _ (dfZ_mod_ne p d hd hdp) (res_ne_zero d e hd hde))
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
  exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2⟩

/-- C: for D < P, sum over primes p in (P, 2P] of T_p(D) log p <= sum over pairs of log |Res|. -/
theorem lemmaC (D P : ℕ) (hDP : D < P) :
    ∑ p ∈ (Ioc P (2 * P)).filter Nat.Prime, (T p D : ℝ) * Real.log p
      ≤ ∑ de ∈ pairs D, Real.log |(Res de : ℝ)| := by
  simp only [T, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro de hde
  obtain ⟨hmem, h0, h1⟩ := mem_filter.1 hde
  obtain ⟨hd, he⟩ := mem_product.1 hmem
  have hdD := mem_range.1 hd
  calc ∑ p ∈ (Ioc P (2 * P)).filter Nat.Prime, ((rootsN p de.1 de.2).card : ℝ) * Real.log p
      ≤ ∑ p ∈ (Ioc P (2 * P)).filter Nat.Prime,
          ((Res de).natAbs.factorization p : ℝ) * Real.log p := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpI, hpp⟩ := mem_filter.1 hp
        have hPp := (mem_Ioc.1 hpI).1
        have : Fact p.Prime := ⟨hpp⟩
        apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
        exact_mod_cast rootsN_le p de.1 de.2 h0 h1 (by omega)
    _ ≤ Real.log ((Res de).natAbs : ℕ) := sum_factorization_log_le _ _
    _ = Real.log |(Res de : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

/-- The witness count of lemma5 is at most T_p(D). -/
theorem witness_le_T (p : ℕ) [Fact p.Prime] (S : Finset ℕ) (D : ℕ) (hS : ∀ x ∈ S, x < p) :
    (S.filter (RootWit p D)).card ≤ T p D := by
  classical
  unfold T
  refine le_trans (card_le_card ?_) card_biUnion_le
  intro a ha
  obtain ⟨haS, d, hd, e, he, h0, hde, had, hae⟩ := mem_filter.1 ha
  refine mem_biUnion.2 ⟨(d, e), mem_filter.2 ⟨mem_product.2 ⟨hd, he⟩, h0, hde⟩, ?_⟩
  refine mem_filter.2 ⟨mem_range.2 (hS a haS), ?_, ?_⟩
  · rw [map_dfZ]; exact had
  · rw [map_dfZ]; exact hae

/-- Lemma 5 with T_p: a fibre S in [0, p-1] with |S| >= 2 has |S| <= 2 + wide + T_p(D),
(D+1) * wide <= 2(p-1). -/
theorem lemma5_T (p : ℕ) [Fact p.Prime] (S : Finset ℕ) (D : ℕ) (hS : ∀ x ∈ S, x < p)
    (h2 : 2 ≤ S.card) (hfib : ∀ x ∈ S, ∀ y ∈ S, Hp p x = Hp p y) :
    ∃ wide : ℕ, (D + 1) * wide ≤ 2 * (p - 1) ∧ S.card ≤ 2 + wide + T p D := by
  obtain ⟨w, hw, hc⟩ := lemma5 p S D hS h2 hfib
  exact ⟨w, hw, le_trans hc (Nat.add_le_add_left (witness_le_T p S D hS) _)⟩

end ThreeFive

#print axioms ThreeFive.det_dvd_of_ker
#print axioms ThreeFive.lemma2_dvd
#print axioms ThreeFive.lemma2
#print axioms ThreeFive.res_ne_zero
#print axioms ThreeFive.sum_factorization_log_le
#print axioms ThreeFive.lemmaC
#print axioms ThreeFive.witness_le_T
#print axioms ThreeFive.lemma5_T


/-! ## Lemma 3 (size of Res), Markov step, and the final count of bad primes -/

namespace ThreeFive

open Polynomial Finset

lemma fZ_succ (d : ℕ) : fZ (d + 1) = fZ d * (X + C ((d : ℤ) + 1)) := by
  rw [fZ, fZ, prod_range_succ, C_neg, sub_neg_eq_add]

lemma fZ_natDegree (d : ℕ) : (fZ d).natDegree = d := by
  unfold fZ
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]

/-- Coefficients of f_d = (X+1)...(X+d) are at most (d+1)! in absolute value. -/
lemma coeff_fZ_le (d : ℕ) : ∀ k, |(fZ d).coeff k| ≤ ((d + 1).factorial : ℤ) := by
  induction d with
  | zero =>
    intro k
    simp only [fZ, range_zero, prod_empty, coeff_one]
    split_ifs <;> simp
  | succ d ih =>
    intro k
    rw [fZ_succ, mul_add, coeff_add, coeff_mul_C]
    have h1 : |(fZ d * X).coeff k| ≤ ((d + 1).factorial : ℤ) := by
      cases k with
      | zero => rw [coeff_mul_X_zero, abs_zero]; positivity
      | succ k => rw [coeff_mul_X]; exact ih k
    have h3 : |(fZ d).coeff k * ((d : ℤ) + 1)| = |(fZ d).coeff k| * ((d : ℤ) + 1) := by
      rw [abs_mul, abs_of_pos (show (0 : ℤ) < (d : ℤ) + 1 by positivity)]
    have h4 := abs_add_le ((fZ d * X).coeff k) ((fZ d).coeff k * ((d : ℤ) + 1))
    rw [h3] at h4
    have h5 : |(fZ d).coeff k| * ((d : ℤ) + 1) ≤ ((d + 1).factorial : ℤ) * ((d : ℤ) + 1) :=
      mul_le_mul_of_nonneg_right (ih k) (by positivity)
    have hf : ((d + 1 + 1).factorial : ℤ)
        = ((d + 1).factorial : ℤ) + ((d + 1).factorial : ℤ) * ((d : ℤ) + 1) := by
      rw [Nat.factorial_succ (d + 1)]; push_cast; ring
    rw [hf]
    linarith

lemma nat_coeff_bound (d D : ℕ) (hd : d ≤ D) : (d + 1).factorial * d ≤ (D + 2) ^ (D + 2) :=
  calc (d + 1).factorial * d ≤ (d + 2) * (d + 1).factorial := by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    _ = (d + 2).factorial := (Nat.factorial_succ (d + 1)).symm
    _ ≤ (d + 2) ^ (d + 2) := Nat.factorial_le_pow _
    _ ≤ (D + 2) ^ (d + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (D + 2) ^ (D + 2) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Coefficients of f_d' (d <= D) are at most (D+2)^(D+2) in absolute value. -/
lemma coeff_dfZ_le (D d : ℕ) (hd : d ≤ D) (k : ℕ) :
    |(derivative (fZ d)).coeff k| ≤ (((D + 2) ^ (D + 2) : ℕ) : ℤ) := by
  rw [coeff_derivative]
  by_cases hk : k + 1 ≤ d
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (k : ℤ) + 1)]
    have h1 := coeff_fZ_le d (k + 1)
    have h2 : ((k : ℤ) + 1) ≤ (d : ℤ) := by exact_mod_cast hk
    have h3 : |(fZ d).coeff (k + 1)| * ((k : ℤ) + 1) ≤ ((d + 1).factorial : ℤ) * (d : ℤ) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (((d + 1).factorial * d : ℕ) : ℤ) ≤ (((D + 2) ^ (D + 2) : ℕ) : ℤ) := by
      exact_mod_cast nat_coeff_bound d D hd
    push_cast at h4 ⊢
    linarith
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [fZ_natDegree]; omega), zero_mul, abs_zero]
    positivity

/-- Every entry of the Sylvester matrix is 0 or a coefficient of F or G. -/
lemma sylvester_entry_le (F G : ℤ[X]) (m n : ℕ) (B : ℤ) (hB : 0 ≤ B)
    (hF : ∀ k, |F.coeff k| ≤ B) (hG : ∀ k, |G.coeff k| ≤ B) (i j : Fin (m + n)) :
    |sylvester F G m n i j| ≤ B := by
  unfold sylvester
  rw [Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    rw [Fin.addCases_left]
    split_ifs
    · exact hG _
    · simpa using hB
  | right j₁ =>
    rw [Fin.addCases_right]
    split_ifs
    · exact hF _
    · simpa using hB

lemma nat_res_bound (D N : ℕ) (hN : N ≤ 2 * D) :
    N.factorial * ((D + 2) ^ (D + 2)) ^ N ≤ (D + 2) ^ (2 * (D + 2) * (D + 4)) := by
  have h1 : N.factorial ≤ ((D + 2) ^ 2) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (by nlinarith) N)
  calc N.factorial * ((D + 2) ^ (D + 2)) ^ N ≤ ((D + 2) ^ 2) ^ N * ((D + 2) ^ (D + 2)) ^ N :=
        Nat.mul_le_mul_right _ h1
    _ = (D + 2) ^ ((D + 4) * N) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ (D + 2) ^ (2 * (D + 2) * (D + 4)) := by
        apply Nat.pow_le_pow_right (by omega)
        calc (D + 4) * N ≤ (D + 4) * (2 * (D + 2)) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (D + 2) * (D + 4) := by ring

/-- Lemma 3 (integer form): for d, e <= D, |Res(f_d', f_e')| <= (D+2)^(2(D+2)(D+4)).
Hadamard is not needed: |det| <= n! * (max entry)^n (Mathlib `Matrix.det_le`). -/
theorem res_abs_le (D : ℕ) (de : ℕ × ℕ) (hd : de.1 ≤ D) (he : de.2 ≤ D) :
    |Res de| ≤ (((D + 2) ^ (2 * (D + 2) * (D + 4)) : ℕ) : ℤ) := by
  set F := derivative (fZ de.1)
  set G := derivative (fZ de.2)
  have hm : F.natDegree ≤ D :=
    (natDegree_derivative_le _).trans (by rw [fZ_natDegree]; omega)
  have hn : G.natDegree ≤ D :=
    (natDegree_derivative_le _).trans (by rw [fZ_natDegree]; omega)
  have hdet := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := sylvester F G F.natDegree G.natDegree) (x := (((D + 2) ^ (D + 2) : ℕ) : ℤ))
    (fun i j => by
      rw [AbsoluteValue.abs_apply]
      exact sylvester_entry_le F G _ _ _ (by positivity)
        (coeff_dfZ_le D de.1 hd) (coeff_dfZ_le D de.2 he) i j)
  rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at hdet
  have hres : Res de = (sylvester F G F.natDegree G.natDegree).det := rfl
  rw [hres]
  refine hdet.trans ?_
  have := nat_res_bound D (F.natDegree + G.natDegree) (by omega)
  exact_mod_cast this

/-- Lemma 3 (log form): log |Res(f_d', f_e')| <= 2 (D+2)(D+4) log(D+2) for each pair 0 < d < e <= D. -/
theorem lemma3 (D : ℕ) (de : ℕ × ℕ) (hde : de ∈ pairs D) :
    Real.log |(Res de : ℝ)| ≤ 2 * ((D : ℝ) + 2) * ((D : ℝ) + 4) * Real.log ((D : ℝ) + 2) := by
  obtain ⟨hmem, h0, h1⟩ := mem_filter.1 hde
  obtain ⟨hd, he⟩ := mem_product.1 hmem
  have hb := res_abs_le D de (by have := mem_range.1 hd; omega) (by have := mem_range.1 he; omega)
  have hne' : Res de ≠ 0 := res_ne_zero de.1 de.2 h0 h1
  have hne : (Res de : ℝ) ≠ 0 := Int.cast_ne_zero.2 hne'
  have hb' : |(Res de : ℝ)| ≤ ((D : ℝ) + 2) ^ (2 * (D + 2) * (D + 4)) := by
    have := (Int.cast_le (R := ℝ)).2 hb
    push_cast at this
    exact this
  calc Real.log |(Res de : ℝ)| ≤ Real.log (((D : ℝ) + 2) ^ (2 * (D + 2) * (D + 4))) :=
        Real.log_le_log (abs_pos.2 hne) hb'
    _ = _ := by rw [Real.log_pow]; push_cast; ring

lemma log_D2_nonneg (D : ℕ) : 0 ≤ Real.log ((D : ℝ) + 2) :=
  Real.log_nonneg (by have : (0 : ℝ) ≤ D := Nat.cast_nonneg D; linarith)

/-- Sum of Lemma 3 over the pairs: at most (D+1)^2 * 2(D+2)(D+4) log(D+2). -/
theorem sum_log_res_le (D : ℕ) :
    ∑ de ∈ pairs D, Real.log |(Res de : ℝ)|
      ≤ ((D : ℝ) + 1) ^ 2 * (2 * ((D : ℝ) + 2) * ((D : ℝ) + 4) * Real.log ((D : ℝ) + 2)) := by
  have hcard : ((pairs D).card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
    have : (pairs D).card ≤ (D + 1) ^ 2 := by
      unfold pairs
      exact (card_filter_le _ _).trans (by simp [card_product, sq])
    exact_mod_cast this
  have hL := log_D2_nonneg D
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  calc ∑ de ∈ pairs D, Real.log |(Res de : ℝ)|
      ≤ ∑ _de ∈ pairs D, 2 * ((D : ℝ) + 2) * ((D : ℝ) + 4) * Real.log ((D : ℝ) + 2) :=
        sum_le_sum (fun de h => lemma3 D de h)
    _ = ((pairs D).card : ℝ) * (2 * ((D : ℝ) + 2) * ((D : ℝ) + 4) * Real.log ((D : ℝ) + 2)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

/-- Markov step: for D < P, #{p prime in (P, 2P] : T_p(D) >= K} * K * log P
<= (D+1)^2 * 2(D+2)(D+4) log(D+2). -/
theorem markov (D P : ℕ) (hDP : D < P) (K : ℝ) :
    (((Ioc P (2 * P)).filter (fun p => p.Prime ∧ K ≤ (T p D : ℝ))).card : ℝ) * K * Real.log P
      ≤ ((D : ℝ) + 1) ^ 2 * (2 * ((D : ℝ) + 2) * ((D : ℝ) + 4) * Real.log ((D : ℝ) + 2)) := by
  set A := (Ioc P (2 * P)).filter Nat.Prime
  set B := (Ioc P (2 * P)).filter (fun p => p.Prime ∧ K ≤ (T p D : ℝ))
  have hBA : B ⊆ A := by
    intro p hp
    obtain ⟨hpI, hpp, -⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨hpI, hpp⟩
  have hlogP : 0 ≤ Real.log P := Real.log_natCast_nonneg P
  calc (B.card : ℝ) * K * Real.log P = ∑ _p ∈ B, K * Real.log P := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ p ∈ B, (T p D : ℝ) * Real.log p := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpI, -, hK'⟩ := mem_filter.1 hp
        have hPp := (mem_Ioc.1 hpI).1
        have hlog : Real.log P ≤ Real.log p :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < P)) (by exact_mod_cast hPp.le)
        exact mul_le_mul hK' hlog hlogP (by positivity)
    _ ≤ ∑ p ∈ A, (T p D : ℝ) * Real.log p :=
        sum_le_sum_of_subset_of_nonneg hBA
          (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
    _ ≤ ∑ de ∈ pairs D, Real.log |(Res de : ℝ)| := lemmaC D P hDP
    _ ≤ _ := sum_log_res_le D

/-- A fibre S in [0, p) of size >= 2 + 2p/(D+1) + K (K > 0) forces T_p(D) >= K. -/
lemma big_fibre_T (p : ℕ) [Fact p.Prime] (D : ℕ) (K : ℝ) (hK : 0 < K) (S : Finset ℕ)
    (hS : ∀ x ∈ S, x < p) (hfib : ∀ x ∈ S, ∀ y ∈ S, Hp p x = Hp p y)
    (hbig : 2 + 2 * (p : ℝ) / ((D : ℝ) + 1) + K ≤ S.card) : K ≤ (T p D : ℝ) := by
  have hq : (0 : ℝ) ≤ 2 * (p : ℝ) / ((D : ℝ) + 1) := by positivity
  have h2 : 2 ≤ S.card := by
    have : (2 : ℝ) ≤ S.card := by linarith
    exact_mod_cast this
  obtain ⟨w, hw, hc⟩ := lemma5_T p S D hS h2 hfib
  have hw' : ((D : ℝ) + 1) * w ≤ 2 * p := by
    have : (D + 1) * w ≤ 2 * p := by omega
    exact_mod_cast this
  have hwq : (w : ℝ) ≤ 2 * (p : ℝ) / ((D : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hc' : (S.card : ℝ) ≤ 2 + w + T p D := by exact_mod_cast hc
  linarith

open Classical in
/-- Primes p in (P, 2P] having a fibre of the harmonic map mod p (a set S in [0, p) on which
all H_x agree mod p) of size >= 2 + 2p/(D+1) + K, i.e. max fibre size M_p >= 2 + 2p/(D+1) + K. -/
noncomputable def badPrimes (D P : ℕ) (K : ℝ) : Finset ℕ :=
  (Ioc P (2 * P)).filter (fun p => p.Prime ∧ ∃ S : Finset ℕ, (∀ x ∈ S, x < p) ∧
    (∀ x ∈ S, ∀ y ∈ S, Hp p x = Hp p y) ∧ 2 + 2 * (p : ℝ) / ((D : ℝ) + 1) + K ≤ S.card)

open Classical in
lemma mem_badPrimes {D P : ℕ} {K : ℝ} {p : ℕ} :
    p ∈ badPrimes D P K ↔ p ∈ Ioc P (2 * P) ∧ p.Prime ∧ ∃ S : Finset ℕ, (∀ x ∈ S, x < p) ∧
      (∀ x ∈ S, ∀ y ∈ S, Hp p x = Hp p y) ∧ 2 + 2 * (p : ℝ) / ((D : ℝ) + 1) + K ≤ S.card := by
  unfold badPrimes
  exact mem_filter

/-- Final count (explicit, nonasymptotic): for D < P and K > 0,
#{p prime in (P,2P] : M_p >= 2 + 2p/(D+1) + K} * K * log P <= (D+1)^2 * 2(D+2)(D+4) log(D+2). -/
theorem final_count (D P : ℕ) (hDP : D < P) (K : ℝ) (hK : 0 < K) :
    ((badPrimes D P K).card : ℝ) * K * Real.log P
      ≤ ((D : ℝ) + 1) ^ 2 * (2 * ((D : ℝ) + 2) * ((D : ℝ) + 4) * Real.log ((D : ℝ) + 2)) := by
  refine le_trans ?_ (markov D P hDP K)
  have hsub : badPrimes D P K ⊆ (Ioc P (2 * P)).filter (fun p => p.Prime ∧ K ≤ (T p D : ℝ)) := by
    intro p hp
    obtain ⟨hpI, hpp, S, hS, hfib, hbig⟩ := mem_badPrimes.1 hp
    have : Fact p.Prime := ⟨hpp⟩
    exact mem_filter.2 ⟨hpI, hpp, big_fibre_T p D K hK S hS hfib hbig⟩
  have hc : ((badPrimes D P K).card : ℝ)
      ≤ (((Ioc P (2 * P)).filter (fun p => p.Prime ∧ K ≤ (T p D : ℝ))).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have hlogP : 0 ≤ Real.log P := Real.log_natCast_nonneg P
  apply mul_le_mul_of_nonneg_right _ hlogP
  exact mul_le_mul_of_nonneg_right hc hK.le

/-- Division form, 2 <= P. -/
theorem final_div (D P : ℕ) (hDP : D < P) (hP : 2 ≤ P) (K : ℝ) (hK : 0 < K) :
    ((badPrimes D P K).card : ℝ)
      ≤ ((D : ℝ) + 1) ^ 2 * (2 * ((D : ℝ) + 2) * ((D : ℝ) + 4) * Real.log ((D : ℝ) + 2))
        / (K * Real.log P) := by
  have hlog : 0 < Real.log P := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  rw [le_div_iff₀ (by positivity)]
  have := final_count D P hDP K hK
  linarith [mul_assoc ((badPrimes D P K).card : ℝ) K (Real.log P)]

/-- The same with the shape C D^4 log(D+2): C = 120, for 1 <= D < P. -/
theorem final_count_D4 (D P : ℕ) (hD : 1 ≤ D) (hDP : D < P) (K : ℝ) (hK : 0 < K) :
    ((badPrimes D P K).card : ℝ) * K * Real.log P ≤ 120 * (D : ℝ) ^ 4 * Real.log ((D : ℝ) + 2) := by
  refine (final_count D P hDP K hK).trans ?_
  have hL := log_D2_nonneg D
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have ha : ((D : ℝ) + 1) ^ 2 ≤ (2 * (D : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hb : ((D : ℝ) + 2) * ((D : ℝ) + 4) ≤ (3 * (D : ℝ)) * (5 * (D : ℝ)) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hab : ((D : ℝ) + 1) ^ 2 * (((D : ℝ) + 2) * ((D : ℝ) + 4))
      ≤ (2 * (D : ℝ)) ^ 2 * ((3 * (D : ℝ)) * (5 * (D : ℝ))) :=
    mul_le_mul ha hb (by positivity) (by positivity)
  have := mul_le_mul_of_nonneg_right hab (show (0 : ℝ) ≤ 2 * Real.log ((D : ℝ) + 2) by linarith)
  nlinarith [this]

/-
Asymptotic 3/5 corollary (comment only, not formalised): take D = floor(P^(2/5)) and
K = P^(3/5) * (log P)^2. Then final_div gives
  #{p in (P,2P] prime : M_p >= 2 + 2p/(D+1) + K} <= 120 D^4 log(D+2) / (K log P)
    << P^(8/5) / (P^(3/5) (log P)^2) = P / (log P)^2 = o(pi(2P) - pi(P)),
while 2 + 2p/(D+1) + K << P^(3/5) (log P)^2. Summing over dyadic P: for all primes p outside
a set of relative density 0, M_p << p^(3/5) (log p)^2.
-/

end ThreeFive

#print axioms ThreeFive.coeff_fZ_le
#print axioms ThreeFive.res_abs_le
#print axioms ThreeFive.lemma3
#print axioms ThreeFive.sum_log_res_le
#print axioms ThreeFive.markov
#print axioms ThreeFive.big_fibre_T
#print axioms ThreeFive.final_count
#print axioms ThreeFive.final_div
#print axioms ThreeFive.final_count_D4
