
/-! ## Eswarathasan-Levine inclusion theorem (1991), machine-checked 28 Dec 2026.
For a prime p >= 5: p - 1, p^2 - p and p^2 - 1 are in J_p.
Uses Wolstenholme's harmonic theorem (p^2 divides num H_(p-1)) from fahad-96/wolstenholme-zolotarev
(Apache-2.0, inlined above). Key step `U_mod`: U_N = H_N - H_(N/p)/p is congruent to H_(N mod p) modulo p. -/

def S (p : ℕ) : Set ℕ := {n | 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num}

lemma pint_mul {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) :
    ¬ p ∣ (x * y).den := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp (dvd_trans h (Rat.mul_den_dvd x y)) with h1 | h1
  · exact hx h1
  · exact hy h1

lemma pint_of_mul {p : ℕ} (hp : p.Prime) {q : ℚ} {D : ℕ} {N : ℤ} (hN : (N : ℚ) = D * q)
    (hD : ¬ p ∣ D) : ¬ p ∣ q.den :=
  fun h => hD (h.trans (Wolstenholme.den_dvd_of_intCast_eq_mul hN))

lemma hden_pm1 {p : ℕ} (hp : p.Prime) : ¬ p ∣ (harmonic (p - 1)).den := fun h ↦
  hp.coprime_iff_not_dvd.1 (Wolstenholme.coprime_factorial_sub_one hp)
    (h.trans (Wolstenholme.harmonic_den_dvd_factorial (p - 1)))

lemma W2 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : ¬ p ∣ (harmonic (p - 1) / p / p).den := by
  obtain ⟨k, hk⟩ := Wolstenholme.sq_dvd_harmonic_num hp h5
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  apply pint_of_mul hp (N := k) (D := (harmonic (p - 1)).den) _ (hden_pm1 hp)
  have hkq : ((harmonic (p - 1)).num : ℚ) = (p : ℚ) ^ 2 * k := by exact_mod_cast hk
  have e : ((harmonic (p - 1)).den : ℚ) * (harmonic (p - 1) / p / p)
      = (harmonic (p - 1) * (harmonic (p - 1)).den) / (p : ℚ) ^ 2 := by ring
  rw [e, Rat.mul_den_eq_num, hkq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hp0)]

lemma W1 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : ¬ p ∣ (harmonic (p - 1) / p).den := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e : harmonic (p - 1) / p = (harmonic (p - 1) / p / p) * ((p : ℕ) : ℚ) := by field_simp
  rw [e]
  exact pint_mul hp (W2 hp h5) (by simp [hp.ne_one])

lemma U_succ_dvd {p : ℕ} (hp : p.Prime) (N : ℕ) (hd : p ∣ N + 1) : U p (N + 1) = U p N := by
  have hq : (N + 1) / p = N / p + 1 := Nat.succ_div_of_dvd hd
  have hm : p * (N / p + 1) = N + 1 := by rw [← hq]; exact Nat.mul_div_cancel' hd
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq0 : ((N / p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  simp only [U, hq, harmonic_succ]
  have : ((N + 1 : ℕ) : ℚ) = (p : ℚ) * ((N / p + 1 : ℕ) : ℚ) := by exact_mod_cast hm.symm
  rw [this]
  field_simp
  ring

lemma frac_step (p q r : ℕ) (hp0 : (p : ℚ) ≠ 0) :
    (((-((q : ℕ) : ℤ)) : ℤ) : ℚ) = (((p * q + r + 1) * (r + 1) : ℕ) : ℚ) *
      ((((p * q + r + 1 : ℕ) : ℚ)⁻¹ - ((r + 1 : ℕ) : ℚ)⁻¹) / p) := by
  have a1 : (p : ℚ) * q + r + 1 ≠ 0 := by positivity
  have a2 : (r : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma U_mod {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (N : ℕ) :
    ¬ p ∣ ((U p N - harmonic (N % p)) / p).den := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  induction N with
  | zero =>
    have : (U p 0 - harmonic (0 % p)) / p = 0 := by simp [U]
    rw [this]; simp [hp.ne_one]
  | succ N ih =>
    have h1 := Nat.div_add_mod N p
    have h2 := Nat.mod_lt N hp.pos
    by_cases hd : p ∣ N + 1
    · have hr : N % p = p - 1 := by
        obtain ⟨c, hc⟩ := hd
        have hlt : N / p < c := by
          by_contra hh
          have := Nat.mul_le_mul_left p (show c ≤ N / p by omega)
          omega
        have hle : c ≤ N / p + 1 := by
          by_contra hh
          have := Nat.mul_le_mul_left p (show N / p + 2 ≤ c by omega)
          rw [mul_add] at this
          omega
        have hc' : c = N / p + 1 := by omega
        rw [hc', mul_add, mul_one] at hc
        omega
      have hq0 : (N + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hd
      rw [U_succ_dvd hp N hd, hq0, harmonic_zero, sub_zero]
      have : U p N / p = (U p N - harmonic (N % p)) / p + harmonic (p - 1) / p := by
        rw [hr]; ring
      rw [this]
      exact pint_add hp ih (W1 hp h5)
    · have h3 : N % p + 1 < p := by
        by_contra hh
        have : N % p = p - 1 := by omega
        apply hd
        exact ⟨N / p + 1, by rw [mul_add, mul_one]; omega⟩
      have hr : (N + 1) % p = N % p + 1 := by
        have : N + 1 = (N % p + 1) + p * (N / p) := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
      have hq : (N + 1) / p = N / p := Nat.succ_div_of_not_dvd hd
      have e : U p (N + 1) = U p N + ((N + 1 : ℕ) : ℚ)⁻¹ := by
        simp only [U, hq, harmonic_succ]; ring
      rw [e, hr, harmonic_succ]
      have : (U p N + ((N + 1 : ℕ) : ℚ)⁻¹ - (harmonic (N % p) + ((N % p + 1 : ℕ) : ℚ)⁻¹)) / p
          = (U p N - harmonic (N % p)) / p
            + ((((N + 1 : ℕ) : ℚ))⁻¹ - ((N % p + 1 : ℕ) : ℚ)⁻¹) / p := by ring
      rw [this]
      apply pint_add hp ih
      have key := frac_step p (N / p) (N % p) hp0
      rw [h1] at key
      apply pint_of_mul hp key
      intro hdd
      rcases (Nat.Prime.dvd_mul hp).mp hdd with h4 | h4
      · exact hd h4
      · exact absurd (Nat.le_of_dvd (by omega) h4) (by omega)

lemma big {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (M : ℕ) (hM : M / p = p - 1)
    (hR : ¬ p ∣ (harmonic (M % p) / p).den) : (p : ℤ) ∣ (harmonic M).num := by
  by_contra hc
  have hd := den_div_p hp hc
  have e : harmonic M / p = harmonic (p - 1) / p / p
      + ((U p M - harmonic (M % p)) / p + harmonic (M % p) / p) := by
    rw [← hM]; simp only [U]; ring
  rw [e] at hd
  exact pint_add hp (W2 hp h5) (pint_add hp (U_mod hp h5 M) hR) hd

/-- Eswarathasan-Levine (1991): for every prime p >= 5, {p - 1, p^2 - p, p^2 - 1} ⊆ J_p. -/
theorem el_three {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ({p - 1, p ^ 2 - p, p ^ 2 - 1} : Set ℕ) ⊆ S p := by
  have e1 := Nat.mul_sub_one p p
  have e2 : p ^ 2 = p * p := sq p
  have e3 := Nat.le_mul_self p
  have e4 : 2 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
  have hlt : p - 1 < p := by omega
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl
  · exact ⟨by omega, dvd_trans (dvd_pow_self _ two_ne_zero) (Wolstenholme.sq_dvd_harmonic_num hp h5)⟩
  · have e : p ^ 2 - p = p * (p - 1) := by omega
    refine ⟨by omega, big hp h5 _ ?_ ?_⟩
    · rw [e, Nat.mul_div_cancel_left _ hp.pos]
    · rw [e, Nat.mul_mod_right, harmonic_zero, zero_div]; simp [hp.ne_one]
  · have e : p ^ 2 - 1 = (p - 1) + p * (p - 1) := by omega
    refine ⟨by omega, big hp h5 _ ?_ ?_⟩
    · rw [e, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hlt, zero_add]
    · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]; exact W1 hp h5

#print axioms el_three
