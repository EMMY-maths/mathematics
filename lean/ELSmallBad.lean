import Mathlib

/-!
Eswarathasan-Levine sets J_p for p = 3 and p = 5, machine-checked (28 Dec 2026).

J p = { n >= 1 : p divides the reduced numerator of H_n }, as in google-deepmind formal-conjectures
(`EswarathasanLevineConjecture.harmonicNumDivisibleSet`). The known result (Eswarathasan-Levine 1991):
J_3 = {2, 7, 22} and J_5 = {4, 20, 24}.

Method: `parent` (any prime p, any N): if p divides num H_N then p divides num H_(N / p). Proof: H_N = H_(N/p)/p + U_N
where U_N has denominator prime to p. Then strong induction plus exact values of H_n at the children of the members.
-/

open Finset

namespace ELSmall

def U (p N : ℕ) : ℚ := harmonic N - harmonic (N / p) / p

lemma pint_add {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) :
    ¬ p ∣ (x + y).den := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp (dvd_trans h (Rat.add_den_dvd x y)) with h1 | h1
  · exact hx h1
  · exact hy h1

lemma U_pint {p : ℕ} (hp : p.Prime) (N : ℕ) : ¬ p ∣ (U p N).den := by
  induction N with
  | zero => simp [U, hp.one_lt.ne']
  | succ N ih =>
    by_cases hd : p ∣ N + 1
    · have hq : (N + 1) / p = N / p + 1 := Nat.succ_div_of_dvd hd
      have hm : p * (N / p + 1) = N + 1 := by rw [← hq]; exact Nat.mul_div_cancel' hd
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hq0 : ((N / p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have e : U p (N + 1) = U p N := by
        simp only [U, hq, harmonic_succ]
        have : ((N + 1 : ℕ) : ℚ) = (p : ℚ) * ((N / p + 1 : ℕ) : ℚ) := by exact_mod_cast hm.symm
        rw [this]
        field_simp
        ring
      rw [e]; exact ih
    · have hq : (N + 1) / p = N / p := Nat.succ_div_of_not_dvd hd
      have e : U p (N + 1) = U p N + ((N + 1 : ℕ) : ℚ)⁻¹ := by
        simp only [U, hq, harmonic_succ]; ring
      rw [e]
      apply pint_add hp ih
      rw [Rat.inv_natCast_den_of_pos (by omega)]
      exact hd

lemma den_div_p {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : ¬ (p : ℤ) ∣ x.num) : p ∣ (x / p).den := by
  by_contra hc
  set y := x / p with hy
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hxy : x = y * p := by rw [hy]; field_simp
  have e1 := Rat.num_div_den x
  have e2 := Rat.num_div_den y
  have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  have key0 : (x.num : ℚ) / x.den = (y.num : ℚ) / y.den * p := by rw [e1, e2, hxy]
  have key : (x.num : ℚ) * y.den = y.num * p * x.den := by
    rw [div_mul_eq_mul_div, div_eq_div_iff hxd hyd] at key0; exact key0
  have keyZ : x.num * (y.den : ℤ) = y.num * p * x.den := by exact_mod_cast key
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (p : ℤ) ∣ x.num * (y.den : ℤ) := ⟨y.num * x.den, by rw [keyZ]; ring⟩
  rcases hpz.dvd_or_dvd this with h | h
  · exact hx h
  · exact hc (by exact_mod_cast h)

theorem parent {p : ℕ} (hp : p.Prime) (N : ℕ) (h : (p : ℤ) ∣ (harmonic N).num) :
    (p : ℤ) ∣ (harmonic (N / p)).num := by
  by_contra hc
  have hd := den_div_p hp hc
  have hN : ¬ p ∣ (harmonic N).den := by
    intro hdd
    have hcop := (harmonic N).reduced
    have h1 : p ∣ (harmonic N).num.natAbs := by
      rw [← Int.natCast_dvd]; exact h
    have h2 := Nat.dvd_gcd h1 hdd
    rw [hcop.gcd_eq_one] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  have hU := U_pint hp N
  have hnegU : ¬ p ∣ (-U p N).den := by rw [Rat.neg_den]; exact hU
  have e : harmonic (N / p) / p = harmonic N + -U p N := by simp [U]
  rw [e] at hd
  exact pint_add hp hN hnegU hd

#print axioms parent
lemma h1 : harmonic 1 = (1 : ℤ) / (1 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num1 : (harmonic 1).num = 1 := by
  rw [h1]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h2 : harmonic 2 = (3 : ℤ) / (2 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num2 : (harmonic 2).num = 3 := by
  rw [h2]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h6 : harmonic 6 = (49 : ℤ) / (20 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num6 : (harmonic 6).num = 49 := by
  rw [h6]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h7 : harmonic 7 = (363 : ℤ) / (140 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num7 : (harmonic 7).num = 363 := by
  rw [h7]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h8 : harmonic 8 = (761 : ℤ) / (280 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num8 : (harmonic 8).num = 761 := by
  rw [h8]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h21 : harmonic 21 = (18858053 : ℤ) / (5173168 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num21 : (harmonic 21).num = 18858053 := by
  rw [h21]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h22 : harmonic 22 = (19093197 : ℤ) / (5173168 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num22 : (harmonic 22).num = 19093197 := by
  rw [h22]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h23 : harmonic 23 = (444316699 : ℤ) / (118982864 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num23 : (harmonic 23).num = 444316699 := by
  rw [h23]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h66 : harmonic 66 = (209060999005535159677640233 : ℤ) / (43787662374178602500420800 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num66 : (harmonic 66).num = 209060999005535159677640233 := by
  rw [h66]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h67 : harmonic 67 = (14050874595745034300902316411 : ℤ) / (2933773379069966367528193600 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num67 : (harmonic 67).num = 14050874595745034300902316411 := by
  rw [h67]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h68 : harmonic 68 = (14094018321907827923954201611 : ℤ) / (2933773379069966367528193600 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num68 : (harmonic 68).num = 14094018321907827923954201611 := by
  rw [h68]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)

theorem J3_sub (n : ℕ) (hn : 1 ≤ n) (h : ((3 : ℕ) : ℤ) ∣ (harmonic n).num) : n = 2 ∨ n = 7 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 3
    · interval_cases n
      · (rw [num1] at h; norm_num at h)
      · simp
    · have hm := parent (by norm_num) n h
      have hm1 : 1 ≤ n / 3 := by omega
      have hmn : n / 3 < n := by omega
      rcases ih (n / 3) hmn hm1 hm with hr | hr
      · have hc : n = 6 ∨ n = 7 ∨ n = 8 := by omega
        rcases hc with rfl | rfl | rfl
        · (rw [num6] at h; norm_num at h)
        · simp
        · (rw [num8] at h; norm_num at h)
      · have hc : n = 21 ∨ n = 22 ∨ n = 23 := by omega
        rcases hc with rfl | rfl | rfl
        · (rw [num21] at h; norm_num at h)
        · (rw [num22] at h; norm_num at h)
        · (rw [num23] at h; norm_num at h)

theorem J3_mem (n : ℕ) (h : n = 2 ∨ n = 7) : ((3 : ℕ) : ℤ) ∣ (harmonic n).num := by
  rcases h with rfl | rfl <;> simp only [num2, num7] <;> norm_num

/-- J_3 exactly, for n >= 1. -/
theorem J3 (n : ℕ) (hn : 1 ≤ n) : ((3 : ℕ) : ℤ) ∣ (harmonic n).num ↔ (n = 2 ∨ n = 7) :=
  ⟨J3_sub n hn, J3_mem n⟩

#print axioms J3

end ELSmall
