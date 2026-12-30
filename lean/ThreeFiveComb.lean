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
