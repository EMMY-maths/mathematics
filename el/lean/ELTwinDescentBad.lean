import Mathlib

/-!
Twin-family descent (29 Dec 2026), abstract form used for the twins U_n = T_n/(p-1).

Setting: f n is the twin partial sum, s n its p-integral part, par n = (n - r) / p its parent, and for n >= r
    f n = s n + f (par n) / p.
Member n means p divides the reduced numerator of f n.
Claim 1 (`twin_parent`): a member n >= r has a member parent.
Claim 2 (`twin_descent`): if par n < n for n >= r, every member descends to a member root k < r. So an empty
root level (the level-0 lemma) gives an empty family.
-/

namespace ELTwin

lemma pint_add {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) :
    ¬ p ∣ (x + y).den := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp (dvd_trans h (Rat.add_den_dvd x y)) with h1 | h1
  · exact hx h1
  · exact hy h1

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


theorem twin_parent {p : ℕ} (hp : p.Prime) (f s : ℕ → ℚ) (par : ℕ → ℕ) (r : ℕ)
    (hs : ∀ n, ¬ p ∣ (s n).den) (hrec : ∀ n, r ≤ n → f n = s n + f (par n) / p)
    (n : ℕ) (hn : r ≤ n) (h : (p : ℤ) ∣ (f n).num) : (p : ℤ) ∣ (f (par n)).num := by
  by_contra hc
  have hd := den_div_p hp hc
  have hN : ¬ p ∣ (f n).den := by
    intro hdd
    have h1 : p ∣ (f n).num.natAbs := by rw [← Int.natCast_dvd]; exact h
    have h2 := Nat.dvd_gcd h1 hdd
    rw [(f n).reduced.gcd_eq_one] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  have hneg : ¬ p ∣ (-s n).den := by rw [Rat.neg_den]; exact hs n
  have e : f (par n) / p = f n + -s n := by rw [hrec n hn]; ring
  rw [e] at hd
  exact pint_add hp hN hneg hd

theorem twin_descent {p : ℕ} (hp : p.Prime) (f s : ℕ → ℚ) (par : ℕ → ℕ) (r : ℕ)
    (hs : ∀ n, ¬ p ∣ (s n).den) (hrec : ∀ n, r ≤ n → f n = s n + f (par n) / p)
    (hlt : ∀ n, r ≤ n → par n ≤ n)
    (hroot : ∀ k, k < r → ¬ (p : ℤ) ∣ (f k).num) :
    ∀ n, ¬ (p : ℤ) ∣ (f n).num := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : r ≤ n
    · intro h
      exact ih (par n) (hlt n hn) (twin_parent hp f s par r hs hrec n hn h)
    · exact hroot n (by omega)

end ELTwin

#print axioms ELTwin.twin_descent
