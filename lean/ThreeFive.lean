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

#print axioms ThreeFive.diam_sum_le
#print axioms ThreeFive.wide_count
#print axioms ThreeFive.lemma5_comb
#print axioms ThreeFive.lemma1
#print axioms ThreeFive.lemma1_C
#print axioms ThreeFive.link
#print axioms ThreeFive.common_root
#print axioms ThreeFive.lemma5
