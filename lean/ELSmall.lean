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

theorem J3_sub (n : ℕ) (hn : 1 ≤ n) (h : ((3 : ℕ) : ℤ) ∣ (harmonic n).num) : n = 2 ∨ n = 7 ∨ n = 22 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 3
    · interval_cases n
      · (rw [num1] at h; norm_num at h)
      · simp
    · have hm := parent (by norm_num) n h
      have hm1 : 1 ≤ n / 3 := by omega
      have hmn : n / 3 < n := by omega
      rcases ih (n / 3) hmn hm1 hm with hr | hr | hr
      · have hc : n = 6 ∨ n = 7 ∨ n = 8 := by omega
        rcases hc with rfl | rfl | rfl
        · (rw [num6] at h; norm_num at h)
        · simp
        · (rw [num8] at h; norm_num at h)
      · have hc : n = 21 ∨ n = 22 ∨ n = 23 := by omega
        rcases hc with rfl | rfl | rfl
        · (rw [num21] at h; norm_num at h)
        · simp
        · (rw [num23] at h; norm_num at h)
      · have hc : n = 66 ∨ n = 67 ∨ n = 68 := by omega
        rcases hc with rfl | rfl | rfl
        · (rw [num66] at h; norm_num at h)
        · (rw [num67] at h; norm_num at h)
        · (rw [num68] at h; norm_num at h)

theorem J3_mem (n : ℕ) (h : n = 2 ∨ n = 7 ∨ n = 22) : ((3 : ℕ) : ℤ) ∣ (harmonic n).num := by
  rcases h with rfl | rfl | rfl <;> simp only [num2, num7, num22] <;> norm_num

/-- J_3 exactly, for n >= 1. -/
theorem J3 (n : ℕ) (hn : 1 ≤ n) : ((3 : ℕ) : ℤ) ∣ (harmonic n).num ↔ (n = 2 ∨ n = 7 ∨ n = 22) :=
  ⟨J3_sub n hn, J3_mem n⟩

#print axioms J3
lemma h3 : harmonic 3 = (11 : ℤ) / (6 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num3 : (harmonic 3).num = 11 := by
  rw [h3]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h4 : harmonic 4 = (25 : ℤ) / (12 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num4 : (harmonic 4).num = 25 := by
  rw [h4]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h20 : harmonic 20 = (55835135 : ℤ) / (15519504 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num20 : (harmonic 20).num = 55835135 := by
  rw [h20]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h24 : harmonic 24 = (1347822955 : ℤ) / (356948592 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num24 : (harmonic 24).num = 1347822955 := by
  rw [h24]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h100 : harmonic 100 = (14466636279520351160221518043104131447711 : ℤ) / (2788815009188499086581352357412492142272 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num100 : (harmonic 100).num = 14466636279520351160221518043104131447711 := by
  rw [h100]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h101 : harmonic 101 = (1463919079240743966268954674710929768361083 : ℤ) / (281670315928038407744716588098661706369472 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num101 : (harmonic 101).num = 1463919079240743966268954674710929768361083 := by
  rw [h101]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h102 : harmonic 102 = (1466680552926312970266451896162877432149019 : ℤ) / (281670315928038407744716588098661706369472 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num102 : (harmonic 102).num = 1466680552926312970266451896162877432149019 := by
  rw [h102]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h103 : harmonic 103 = (151349767267338274345189261892875037217718429 : ℤ) / (29012042540587955997705808574162155756055616 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num103 : (harmonic 103).num = 151349767267338274345189261892875037217718429 := by
  rw [h103]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h104 : harmonic 104 = (151628729214843927768244125436857365638449733 : ℤ) / (29012042540587955997705808574162155756055616 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num104 : (harmonic 104).num = 151628729214843927768244125436857365638449733 := by
  rw [h104]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h120 : harmonic 120 = (18661952910524692834612799443020757786224277983797 : ℤ) / (3475956553913558034594585593659201286533187398464 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num120 : (harmonic 120).num = 18661952910524692834612799443020757786224277983797 := by
  rw [h120]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h121 : harmonic 121 = (2261572258727401391022743318199170893419670823437901 : ℤ) / (420590743023540522185944856832763355670515675214144 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num121 : (harmonic 121).num = 2261572258727401391022743318199170893419670823437901 := by
  rw [h121]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h122 : harmonic 122 = (2265019723834151723171808439976488625843199640447853 : ℤ) / (420590743023540522185944856832763355670515675214144 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num122 : (harmonic 122).num = 2265019723834151723171808439976488625843199640447853 := by
  rw [h122]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h123 : harmonic 123 = (2268439160769302459124539698975128978328325784148781 : ℤ) / (420590743023540522185944856832763355670515675214144 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num123 : (harmonic 123).num = 2268439160769302459124539698975128978328325784148781 := by
  rw [h123]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
lemma h124 : harmonic 124 = (2271831021600137463335716673627006102164378329916637 : ℤ) / (420590743023540522185944856832763355670515675214144 : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num124 : (harmonic 124).num = 2271831021600137463335716673627006102164378329916637 := by
  rw [h124]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)

theorem J5_sub (n : ℕ) (hn : 1 ≤ n) (h : ((5 : ℕ) : ℤ) ∣ (harmonic n).num) : n = 4 ∨ n = 20 ∨ n = 24 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 5
    · interval_cases n
      · (rw [num1] at h; norm_num at h)
      · (rw [num2] at h; norm_num at h)
      · (rw [num3] at h; norm_num at h)
      · simp
    · have hm := parent (by norm_num) n h
      have hm1 : 1 ≤ n / 5 := by omega
      have hmn : n / 5 < n := by omega
      rcases ih (n / 5) hmn hm1 hm with hr | hr | hr
      · have hc : n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl
        · simp
        · (rw [num21] at h; norm_num at h)
        · (rw [num22] at h; norm_num at h)
        · (rw [num23] at h; norm_num at h)
        · simp
      · have hc : n = 100 ∨ n = 101 ∨ n = 102 ∨ n = 103 ∨ n = 104 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl
        · (rw [num100] at h; norm_num at h)
        · (rw [num101] at h; norm_num at h)
        · (rw [num102] at h; norm_num at h)
        · (rw [num103] at h; norm_num at h)
        · (rw [num104] at h; norm_num at h)
      · have hc : n = 120 ∨ n = 121 ∨ n = 122 ∨ n = 123 ∨ n = 124 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl
        · (rw [num120] at h; norm_num at h)
        · (rw [num121] at h; norm_num at h)
        · (rw [num122] at h; norm_num at h)
        · (rw [num123] at h; norm_num at h)
        · (rw [num124] at h; norm_num at h)

theorem J5_mem (n : ℕ) (h : n = 4 ∨ n = 20 ∨ n = 24) : ((5 : ℕ) : ℤ) ∣ (harmonic n).num := by
  rcases h with rfl | rfl | rfl <;> simp only [num4, num20, num24] <;> norm_num

/-- J_5 exactly, for n >= 1. -/
theorem J5 (n : ℕ) (hn : 1 ≤ n) : ((5 : ℕ) : ℤ) ∣ (harmonic n).num ↔ (n = 4 ∨ n = 20 ∨ n = 24) :=
  ⟨J5_sub n hn, J5_mem n⟩

#print axioms J5

end ELSmall
