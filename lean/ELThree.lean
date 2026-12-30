import Mathlib
-- Modified (Apache-2.0 section 4b): the five Wolstenholme files below are inlined with their
-- module, import and public-section lines removed. Their proofs are otherwise unchanged.
-- "LICENSE" in the inlined headers means lean/LICENSE-wolstenholme-Apache-2.0 here; source:
-- github.com/fahad-96/wolstenholme-zolotarev, commit bec02d3023b5ebb2e6c1aaed75c5c72a2e594a90.
/-
Copyright (c) 2026 Fahad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fahad
-/



/-!
# Inverses of small naturals modulo prime powers

Let `p` be a prime and `0 < k < p`. Then `k` is a unit in `ZMod (p ^ n)` for every `n`.
This file collects the facts about these inverses that the rest of the project uses.

## Main results

* `Wolstenholme.natCast_mul_inv_cancel`: `k * k⁻¹ = 1` in `ZMod (p ^ n)`.
* `Wolstenholme.inv_add_inv_sub`: `k⁻¹ + (p - k)⁻¹ = p * (k⁻¹ * (p - k)⁻¹)`.
* `Wolstenholme.castHom_inv_natCast`: reducing `k⁻¹` modulo `p` gives `k⁻¹` in `ZMod p`.
* `Wolstenholme.pow_mul_eq_zero_of_castHom_eq_zero`: if `x` vanishes modulo `p`, then
  `p ^ n * x = 0` in `ZMod (p ^ (n + 1))`.
* `Wolstenholme.prod_Ioo_reflect`: reindexing a product over `0 < k < p` by `k ↦ p - k`.
* `Wolstenholme.dvd_num_of_intCast_eq_mul`: moving a divisibility from an integer `D * q`
  to the numerator of the rational number `q`.
* `Wolstenholme.den_dvd_of_intCast_eq_mul`: if `D * q` is an integer, then the denominator
  of `q` divides `D`.
-/


namespace Wolstenholme

open Finset

variable {p : ℕ}

/-- Reindexing a product over `0 < k < p` by the involution `k ↦ p - k`. -/
@[to_additive /-- Reindexing a sum over `0 < k < p` by the involution `k ↦ p - k`. -/]
theorem prod_Ioo_reflect {M : Type*} [CommMonoid M] (p : ℕ) (f : ℕ → M) :
    ∏ k ∈ Ioo 0 p, f (p - k) = ∏ k ∈ Ioo 0 p, f k := by
  refine prod_nbij' (p - ·) (p - ·) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl <;>
    intro k hk <;> simp only [mem_Ioo] at hk ⊢ <;> omega

/-- A natural number `k` with `0 < k < p` is coprime to every power of the prime `p`. -/
theorem coprime_pow_of_pos_of_lt (hp : p.Prime) {k : ℕ} (hk0 : 0 < k) (hkp : k < p) (n : ℕ) :
    k.Coprime (p ^ n) :=
  (Nat.coprime_of_lt_prime hk0.ne' hkp hp).symm.pow_right n

/-- The prime `p` is coprime to `(p - 1)!`. -/
theorem coprime_factorial_sub_one (hp : p.Prime) : p.Coprime (p - 1).factorial :=
  hp.coprime_factorial_of_lt (Nat.sub_lt hp.pos one_pos)

/-- For `0 < k < p`, the residue of `k` is invertible in `ZMod (p ^ n)`. -/
theorem natCast_mul_inv_cancel (hp : p.Prime) {k : ℕ} (hk0 : 0 < k) (hkp : k < p) (n : ℕ) :
    (k : ZMod (p ^ n)) * (k : ZMod (p ^ n))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one k (coprime_pow_of_pos_of_lt hp hk0 hkp n)

/-- The pairing identity `1 / k + 1 / (p - k) = p / (k (p - k))` in `ZMod (p ^ n)`. -/
theorem inv_add_inv_sub (hp : p.Prime) {k : ℕ} (hk0 : 0 < k) (hkp : k < p) (n : ℕ) :
    (k : ZMod (p ^ n))⁻¹ + ((p - k : ℕ) : ZMod (p ^ n))⁻¹ =
      p * ((k : ZMod (p ^ n))⁻¹ * ((p - k : ℕ) : ZMod (p ^ n))⁻¹) := by
  have ha := natCast_mul_inv_cancel hp hk0 hkp n
  have hb := natCast_mul_inv_cancel hp (Nat.sub_pos_of_lt hkp) (Nat.sub_lt hp.pos hk0) n
  have hab : (k : ZMod (p ^ n)) + ((p - k : ℕ) : ZMod (p ^ n)) = p := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' hkp.le]
  linear_combination (-((p - k : ℕ) : ZMod (p ^ n))⁻¹) * ha + (-(k : ZMod (p ^ n))⁻¹) * hb +
    ((k : ZMod (p ^ n))⁻¹ * ((p - k : ℕ) : ZMod (p ^ n))⁻¹) * hab

/-- Reducing the inverse of `k` modulo `p` gives the inverse of `k` in `ZMod p`. -/
theorem castHom_inv_natCast (hp : p.Prime) {k : ℕ} (hkp : k < p) {n : ℕ} (h : p ∣ p ^ n) :
    ZMod.castHom h (ZMod p) ((k : ZMod (p ^ n))⁻¹) = (k : ZMod p)⁻¹ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [ZMod.inv_zero]
  have h1 := congrArg (ZMod.castHom h (ZMod p)) (natCast_mul_inv_cancel hp hk0 hkp n)
  rw [map_mul, map_natCast, map_one] at h1
  have h2 : (k : ZMod p) * (k : ZMod p)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one k (Nat.coprime_of_lt_prime hk0.ne' hkp hp).symm
  linear_combination (k : ZMod p)⁻¹ * h1 - ZMod.castHom h (ZMod p) (k : ZMod (p ^ n))⁻¹ * h2

/-- If `x` reduces to `0` modulo `p`, then `p ^ n * x = 0` in `ZMod (p ^ (n + 1))`. -/
theorem pow_mul_eq_zero_of_castHom_eq_zero {n : ℕ} {x : ZMod (p ^ (n + 1))}
    (hx : ZMod.castHom (dvd_pow_self p n.add_one_ne_zero) (ZMod p) x = 0) :
    (p : ZMod (p ^ (n + 1))) ^ n * x = 0 := by
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  obtain ⟨c, rfl⟩ := hx
  push_cast
  rw [← mul_assoc, ← pow_succ, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- Let `q` be a rational number and `N = D * q` an integer, where `D` is coprime to `M`.
If `M` divides `N`, then `M` divides the numerator of `q`. -/
theorem dvd_num_of_intCast_eq_mul {q : ℚ} {M D : ℕ} {N : ℤ} (hMD : M.Coprime D)
    (hN : (N : ℚ) = D * q) (hM : (M : ℤ) ∣ N) : (M : ℤ) ∣ q.num := by
  have key : N * q.den = D * q.num := by
    have h : (N : ℚ) * q.den = D * q.num := by rw [hN, mul_assoc, Rat.mul_den_eq_num]
    exact_mod_cast h
  have hcop : IsCoprime (M : ℤ) D := Nat.isCoprime_iff_coprime.2 hMD
  exact hcop.dvd_of_dvd_mul_left (key ▸ dvd_mul_of_dvd_left hM _)

/-- Let `q` be a rational number such that `N = D * q` is an integer. Then the denominator
of `q` divides `D`. -/
theorem den_dvd_of_intCast_eq_mul {q : ℚ} {D : ℕ} {N : ℤ} (hN : (N : ℚ) = D * q) :
    q.den ∣ D := by
  have key : N * q.den = D * q.num := by
    have h : (N : ℚ) * q.den = D * q.num := by rw [hN, mul_assoc, Rat.mul_den_eq_num]
    exact_mod_cast h
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact q.reduced
  exact Int.natCast_dvd_natCast.1 <|
    hcop.dvd_of_dvd_mul_right (key ▸ dvd_mul_left _ _)

end Wolstenholme
/-
Copyright (c) 2026 Fahad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fahad
-/


/-!
# Power sums of residues modulo a prime

For a prime `p` and `0 < m < p - 1` we show that `∑_{0 < k < p} k ^ m` and
`∑_{0 < k < p} k⁻¹ ^ m` vanish in `ZMod p`. The case `m = 2` gives the congruence
`∑ 1 / (k (p - k)) ≡ 0 (mod p)` for `p ≥ 5`, which drives both the harmonic and the
binomial parts of Wolstenholme's theorem.

## Main results

* `Wolstenholme.sum_Ioo_eq_sum_zmod`: a sum over `0 < k < p` is a sum over `ZMod p`
  when the summand vanishes at `0`.
* `Wolstenholme.sum_Ioo_pow_eq_zero` and `Wolstenholme.sum_Ioo_inv_pow_eq_zero`.
* `Wolstenholme.sum_Ioo_inv_mul_inv_sub_eq_zero`: `∑_{0 < k < p} 1 / (k (p - k)) = 0` in `ZMod p`.
-/


namespace Wolstenholme

open Finset

variable {p : ℕ}

/-- A sum over the naturals `0 < k < p` equals the sum over all of `ZMod p`,
provided the summand vanishes at `0`. -/
theorem sum_Ioo_eq_sum_zmod [NeZero p] {M : Type*} [AddCommMonoid M] (f : ZMod p → M)
    (hf : f 0 = 0) :
    ∑ k ∈ Ioo 0 p, f k = ∑ x : ZMod p, f x := by
  rw [← sum_erase univ hf]
  refine sum_nbij' (fun k ↦ (k : ZMod p)) ZMod.val ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro k hk
    rw [mem_Ioo] at hk
    simpa [ZMod.natCast_eq_zero_iff] using Nat.not_dvd_of_pos_of_lt hk.1 hk.2
  · intro x hx
    rw [mem_erase] at hx
    exact mem_Ioo.2 ⟨(ZMod.val_pos).2 hx.1, ZMod.val_lt x⟩
  · intro k hk
    exact ZMod.val_cast_of_lt (mem_Ioo.1 hk).2
  · intro x _
    exact ZMod.natCast_zmod_val x

variable [Fact p.Prime]

/-- For `0 < m < p - 1`, the power sum `∑_{0 < k < p} k ^ m` vanishes in `ZMod p`. -/
theorem sum_Ioo_pow_eq_zero {m : ℕ} (hm0 : m ≠ 0) (hmp : m < p - 1) :
    ∑ k ∈ Ioo 0 p, (k : ZMod p) ^ m = 0 := by
  rw [sum_Ioo_eq_sum_zmod (· ^ m) (zero_pow hm0)]
  exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) m (by rwa [ZMod.card])

/-- For `0 < m < p - 1`, the inverse power sum `∑_{0 < k < p} k⁻¹ ^ m` vanishes in `ZMod p`. -/
theorem sum_Ioo_inv_pow_eq_zero {m : ℕ} (hm0 : m ≠ 0) (hmp : m < p - 1) :
    ∑ k ∈ Ioo 0 p, (k : ZMod p)⁻¹ ^ m = 0 := by
  rw [sum_Ioo_eq_sum_zmod (·⁻¹ ^ m) (by simp [zero_pow hm0]),
    Fintype.sum_bijective _ inv_involutive.bijective (·⁻¹ ^ m) (· ^ m) fun _ ↦ rfl]
  exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) m (by rwa [ZMod.card])

/-- For `p ≥ 5`, the sum `∑_{0 < k < p} 1 / (k (p - k))` vanishes in `ZMod p`. -/
theorem sum_Ioo_inv_mul_inv_sub_eq_zero (h5 : 5 ≤ p) :
    ∑ k ∈ Ioo 0 p, (k : ZMod p)⁻¹ * ((p - k : ℕ) : ZMod p)⁻¹ = 0 := by
  have key : ∀ k ∈ Ioo 0 p,
      (k : ZMod p)⁻¹ * ((p - k : ℕ) : ZMod p)⁻¹ = -((k : ZMod p)⁻¹ ^ 2) := by
    intro k hk
    rw [Nat.cast_sub (mem_Ioo.1 hk).2.le, ZMod.natCast_self, zero_sub, inv_neg, mul_neg, sq]
  rw [sum_congr rfl key, sum_neg_distrib, sum_Ioo_inv_pow_eq_zero two_ne_zero (by omega),
    neg_zero]

end Wolstenholme
/-
Copyright (c) 2026 Fahad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fahad
-/



/-!
# The harmonic sum `1 + 1/2 + ... + 1/(p - 1)` modulo `p ^ 2`

We pair `k` with `p - k` to show that, for a prime `p ≥ 5`,
`∑_{0 < k < p} k⁻¹ = 0` in `ZMod (p ^ 2)`. We also prove the transfer lemmas that
`Wolstenholme.Main` uses to move this congruence to the numerator of `harmonic (p - 1)`.

## Main results

* `Wolstenholme.two_mul_sum_Ioo_inv`: `2 * ∑ k⁻¹ = p * ∑ k⁻¹ (p - k)⁻¹` in `ZMod (p ^ n)`.
* `Wolstenholme.pow_mul_sum_Ioo_inv_mul_inv_sub_eq_zero`: the sum `∑ k⁻¹ (p - k)⁻¹` is a
  multiple of `p`, in the form `p ^ n * ∑ k⁻¹ (p - k)⁻¹ = 0` in `ZMod (p ^ (n + 1))`.
* `Wolstenholme.sum_Ioo_inv_eq_zero`: `∑_{0 < k < p} k⁻¹ = 0` in `ZMod (p ^ 2)` for `p ≥ 5`.
* `Wolstenholme.natCast_sum_factorial_div_pow`: clearing the denominators of `∑ 1 / k ^ m`.
* `Wolstenholme.dvd_sum_inv_pow_num`: if `M` is coprime to `(p - 1)!` and `∑ k⁻¹ ^ m`
  vanishes in `ZMod M`, then `M` divides the numerator of the rational number `∑ 1 / k ^ m`.
* `Wolstenholme.harmonic_den_dvd_factorial`: the denominator of `harmonic n` divides `n !`.
-/


namespace Wolstenholme

open Finset
open scoped Nat

variable {p : ℕ}

/-- Pairing `k` with `p - k`: twice the inverse sum is `p` times `∑ k⁻¹ (p - k)⁻¹`. -/
theorem two_mul_sum_Ioo_inv (hp : p.Prime) (n : ℕ) :
    2 * ∑ k ∈ Ioo 0 p, (k : ZMod (p ^ n))⁻¹ =
      p * ∑ k ∈ Ioo 0 p, (k : ZMod (p ^ n))⁻¹ * ((p - k : ℕ) : ZMod (p ^ n))⁻¹ := by
  have h : ∑ k ∈ Ioo 0 p, ((p - k : ℕ) : ZMod (p ^ n))⁻¹ = ∑ k ∈ Ioo 0 p, (k : ZMod (p ^ n))⁻¹ :=
    sum_Ioo_reflect p fun k ↦ (k : ZMod (p ^ n))⁻¹
  rw [two_mul]
  nth_rw 2 [← h]
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_Ioo] at hk
  exact inv_add_inv_sub hp hk.1 hk.2 n

/-- For `p ≥ 5`, the sum `∑ k⁻¹ (p - k)⁻¹` in `ZMod (p ^ (n + 1))` is a multiple of `p`,
so multiplying it by `p ^ n` gives zero. -/
theorem pow_mul_sum_Ioo_inv_mul_inv_sub_eq_zero (hp : p.Prime) (h5 : 5 ≤ p) (n : ℕ) :
    (p : ZMod (p ^ (n + 1))) ^ n *
      ∑ k ∈ Ioo 0 p, (k : ZMod (p ^ (n + 1)))⁻¹ * ((p - k : ℕ) : ZMod (p ^ (n + 1)))⁻¹ =
        0 := by
  have : Fact p.Prime := ⟨hp⟩
  refine pow_mul_eq_zero_of_castHom_eq_zero ?_
  rw [map_sum]
  refine (sum_congr rfl fun k hk ↦ ?_).trans (sum_Ioo_inv_mul_inv_sub_eq_zero h5)
  rw [mem_Ioo] at hk
  rw [map_mul, castHom_inv_natCast hp hk.2, castHom_inv_natCast hp (Nat.sub_lt hp.pos hk.1)]

/-- **Wolstenholme's harmonic congruence**: for a prime `p ≥ 5`,
`1 + 1/2 + ... + 1/(p - 1) = 0` in `ZMod (p ^ 2)`. -/
theorem sum_Ioo_inv_eq_zero (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ k ∈ Ioo 0 p, (k : ZMod (p ^ 2))⁻¹ = 0 := by
  have hodd : Odd (p ^ 2) := (hp.odd_of_ne_two (by omega)).pow
  have hW : (p : ZMod (p ^ 2)) ^ 1 *
      ∑ k ∈ Ioo 0 p, (k : ZMod (p ^ 2))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹ = 0 :=
    pow_mul_sum_Ioo_inv_mul_inv_sub_eq_zero hp h5 1
  have h := two_mul_sum_Ioo_inv hp 2
  rw [pow_one] at hW
  rw [hW, two_mul] at h
  exact (ZMod.add_self_eq_zero_iff_eq_zero hodd).1 h

/-- The harmonic number `harmonic (p - 1)` as a sum over `0 < k < p`. -/
theorem harmonic_sub_one_eq_sum_Ioo (p : ℕ) :
    harmonic (p - 1) = ∑ k ∈ Ioo 0 p, (k : ℚ)⁻¹ := by
  rw [harmonic, range_eq_Ico, sum_Ico_add' (fun i : ℕ ↦ (i : ℚ)⁻¹) 0 (p - 1) 1]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [mem_Ico, mem_Ioo]
  omega

/-- Clearing denominators: `(p - 1)! ^ m * ∑_{0 < k < p} 1 / k ^ m` is the natural number
`∑_{0 < k < p} ((p - 1)! / k) ^ m`. -/
theorem natCast_sum_factorial_div_pow (p m : ℕ) :
    ((∑ k ∈ Ioo 0 p, ((p - 1)! / k) ^ m : ℕ) : ℚ) =
      ((p - 1)! ^ m : ℕ) * ∑ k ∈ Ioo 0 p, ((k : ℚ) ^ m)⁻¹ := by
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_Ioo] at hk
  rw [Nat.cast_div (Nat.dvd_factorial hk.1 (by omega)) (by exact_mod_cast hk.1.ne'), div_pow,
    div_eq_mul_inv]

/-- The natural number `∑_{0 < k < p} ((p - 1)! / k) ^ m` in `ZMod M`, for `M` coprime
to `(p - 1)!`. -/
theorem natCast_sum_factorial_div_pow_zmod {M : ℕ} (hM : M.Coprime (p - 1)!) (m : ℕ) :
    ((∑ k ∈ Ioo 0 p, ((p - 1)! / k) ^ m : ℕ) : ZMod M) =
      ((p - 1)! : ZMod M) ^ m * ∑ k ∈ Ioo 0 p, (k : ZMod M)⁻¹ ^ m := by
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_Ioo] at hk
  have hdvd : k ∣ (p - 1)! := Nat.dvd_factorial hk.1 (by omega)
  have h1 : (((p - 1)! / k : ℕ) : ZMod M) * k = (p - 1)! := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  have h2 : (k : ZMod M) * (k : ZMod M)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one k (Nat.Coprime.coprime_dvd_left hdvd hM.symm)
  rw [← mul_pow]
  congr 1
  linear_combination (k : ZMod M)⁻¹ * h1 - (((p - 1)! / k : ℕ) : ZMod M) * h2

/-- Transfer to rational numbers. Let `M` be coprime to `(p - 1)!`. If the inverse power
sum `∑_{0 < k < p} k⁻¹ ^ m` vanishes in `ZMod M`, then `M` divides the numerator of the
rational number `∑_{0 < k < p} 1 / k ^ m`. -/
theorem dvd_sum_inv_pow_num {M m : ℕ} (hM : M.Coprime (p - 1)!)
    (h : ∑ k ∈ Ioo 0 p, (k : ZMod M)⁻¹ ^ m = 0) :
    (M : ℤ) ∣ (∑ k ∈ Ioo 0 p, ((k : ℚ) ^ m)⁻¹).num := by
  refine dvd_num_of_intCast_eq_mul (hM.pow_right m)
    (N := (∑ k ∈ Ioo 0 p, ((p - 1)! / k) ^ m : ℕ)) ?_ ?_
  · exact_mod_cast natCast_sum_factorial_div_pow p m
  · rw [Int.natCast_dvd_natCast, ← ZMod.natCast_eq_zero_iff,
      natCast_sum_factorial_div_pow_zmod hM, h, mul_zero]

/-- The denominator of `harmonic n` divides `n !`. -/
theorem harmonic_den_dvd_factorial (n : ℕ) : (harmonic n).den ∣ n ! := by
  have h := natCast_sum_factorial_div_pow (n + 1) 1
  have hH : harmonic n = ∑ k ∈ Ioo 0 (n + 1), (k : ℚ)⁻¹ := by
    simpa using harmonic_sub_one_eq_sum_Ioo (n + 1)
  simp only [pow_one, Nat.add_sub_cancel] at h
  rw [← hH] at h
  exact den_dvd_of_intCast_eq_mul (N := (∑ k ∈ Ioo 0 (n + 1), n ! / k : ℕ)) (by exact_mod_cast h)

end Wolstenholme
/-
Copyright (c) 2026 Fahad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fahad
-/



/-!
# The binomial coefficient `(2p - 1).choose (p - 1)` modulo `p ^ 2` and `p ^ 3`

In `ZMod (p ^ n)` we write
`(2p - 1).choose (p - 1) = ∏_{0 < k < p} (p + k) / k = ∏_{0 < k < p} (1 + p * k⁻¹)`.

* Modulo `p ^ 2` the product is `1 + p * ∑ k⁻¹`, and pairing `k` with `p - k` shows that
  `p * ∑ k⁻¹` vanishes for every odd prime. This is Babbage's theorem.
* Modulo `p ^ 3`, call the product `P`. Pairing the factors for `k` and `p - k` gives
  `P ^ 2 = 1 + p ^ 2 * ∑ 2 / (k (p - k))`. The sum is a multiple of `p` when `p ≥ 5`,
  so `P ^ 2 = 1`. Since `P = 1 + p * b` and `p` is odd, this forces `P = 1`.

## Main results

* `Wolstenholme.choose_mul_factorial_eq_prod`: `C(2p - 1, p - 1) * (p - 1)! = ∏ (p + k)`.
* `Wolstenholme.natCast_choose_eq_prod_one_add`: the product formula in `ZMod (p ^ n)`.
* `Wolstenholme.natCast_choose_eq_one_zmod_sq`: Babbage's theorem in `ZMod (p ^ 2)`.
* `Wolstenholme.natCast_choose_eq_one_zmod_cube`: Wolstenholme's theorem in `ZMod (p ^ 3)`.
-/


namespace Wolstenholme

open Finset
open scoped Nat

variable {p : ℕ}

section CommSemiring

variable {R ι : Type*} [CommSemiring R]

/-- A product of factors `1 + c * f i` has the form `1 + c * b`. -/
theorem exists_prod_one_add_mul (s : Finset ι) (c : R) (f : ι → R) :
    ∃ b, ∏ i ∈ s, (1 + c * f i) = 1 + c * b := by
  refine prod_induction _ (fun x ↦ ∃ b, x = 1 + c * b) ?_ ⟨0, by simp⟩ fun i _ ↦ ⟨f i, rfl⟩
  rintro _ _ ⟨b, rfl⟩ ⟨b', rfl⟩
  exact ⟨b + b' + c * b * b', by ring⟩

/-- If `c ^ 2 = 0`, then `∏ (1 + c * f i) = 1 + c * ∑ f i`. -/
theorem prod_one_add_mul_of_sq_eq_zero (s : Finset ι) {c : R} (hc : c ^ 2 = 0) (f : ι → R) :
    ∏ i ∈ s, (1 + c * f i) = 1 + c * ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [prod_cons, sum_cons, ih]
    calc (1 + c * f a) * (1 + c * ∑ i ∈ s, f i)
        = 1 + c * (f a + ∑ i ∈ s, f i) + c ^ 2 * (f a * ∑ i ∈ s, f i) := by ring
      _ = 1 + c * (f a + ∑ i ∈ s, f i) := by rw [hc, zero_mul, add_zero]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- In a ring where `2` is a unit, an element `y` with `y ^ 3 = 0` and `(1 + y) ^ 2 = 1`
is zero. -/
theorem eq_zero_of_one_add_sq_eq_one (h2 : IsUnit (2 : R)) {y : R} (hy : y ^ 3 = 0)
    (h : (1 + y) ^ 2 = 1) : y = 0 := by
  have hy2 : y ^ 2 = 0 := h2.mul_right_eq_zero.1 (by linear_combination y * h - hy)
  exact h2.mul_right_eq_zero.1 (by linear_combination h - hy2)

end CommRing

/-- The binomial coefficient as a product: `C(2p - 1, p - 1) * (p - 1)! = ∏_{0 < k < p} (p + k)`.
-/
theorem choose_mul_factorial_eq_prod (p : ℕ) :
    (2 * p - 1).choose (p - 1) * (p - 1)! = ∏ k ∈ Ioo 0 p, (p + k) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  rw [show 2 * p - 1 = p + (p - 1) by omega, mul_comm, ← Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.ascFactorial_eq_prod_range]
  refine prod_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> simp only [mem_range, mem_Ioo] at hi ⊢ <;> omega

/-- In `ZMod (p ^ n)`, `C(2p - 1, p - 1) = ∏_{0 < k < p} (1 + p * k⁻¹)`. -/
theorem natCast_choose_eq_prod_one_add (hp : p.Prime) (n : ℕ) :
    ((2 * p - 1).choose (p - 1) : ZMod (p ^ n)) =
      ∏ k ∈ Ioo 0 p, (1 + p * (k : ZMod (p ^ n))⁻¹) := by
  have hfac : ∏ k ∈ Ioo 0 p, (k : ZMod (p ^ n)) = ((p - 1)! : ℕ) := by
    rw [← prod_Ico_id_eq_factorial, Nat.cast_prod]
    refine prod_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [mem_Ioo, mem_Ico]
    omega
  have hunit : IsUnit ((p - 1)! : ZMod (p ^ n)) :=
    (ZMod.unitOfCoprime _ ((coprime_factorial_sub_one hp).symm.pow_right n)).isUnit
  have hprod : ∏ k ∈ Ioo 0 p, ((p : ZMod (p ^ n)) + k) =
      ((p - 1)! : ZMod (p ^ n)) * ∏ k ∈ Ioo 0 p, (1 + p * (k : ZMod (p ^ n))⁻¹) := by
    rw [← hfac, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk ↦ ?_
    rw [mem_Ioo] at hk
    linear_combination (-(p : ZMod (p ^ n))) * natCast_mul_inv_cancel hp hk.1 hk.2 n
  have h := congrArg (Nat.cast : ℕ → ZMod (p ^ n)) (choose_mul_factorial_eq_prod p)
  push_cast at h
  rw [hprod, mul_comm] at h
  exact hunit.mul_left_cancel h

/-- **Babbage's theorem** in `ZMod (p ^ 2)`: for an odd prime `p`,
`C(2p - 1, p - 1) = 1`. -/
theorem natCast_choose_eq_one_zmod_sq (hp : p.Prime) (hp2 : p ≠ 2) :
    ((2 * p - 1).choose (p - 1) : ZMod (p ^ 2)) = 1 := by
  have hodd : Odd (p ^ 2) := (hp.odd_of_ne_two hp2).pow
  have hc : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have h := two_mul_sum_Ioo_inv hp 2
  have key : (p : ZMod (p ^ 2)) * ∑ k ∈ Ioo 0 p, (k : ZMod (p ^ 2))⁻¹ +
      (p : ZMod (p ^ 2)) * ∑ k ∈ Ioo 0 p, (k : ZMod (p ^ 2))⁻¹ = 0 := by
    linear_combination (p : ZMod (p ^ 2)) * h +
      (∑ k ∈ Ioo 0 p, (k : ZMod (p ^ 2))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 2))⁻¹) * hc
  rw [natCast_choose_eq_prod_one_add hp 2, prod_one_add_mul_of_sq_eq_zero _ hc,
    (ZMod.add_self_eq_zero_iff_eq_zero hodd).1 key, add_zero]

/-- **Wolstenholme's theorem** in `ZMod (p ^ 3)`: for a prime `p ≥ 5`,
`C(2p - 1, p - 1) = 1`. -/
theorem natCast_choose_eq_one_zmod_cube (hp : p.Prime) (h5 : 5 ≤ p) :
    ((2 * p - 1).choose (p - 1) : ZMod (p ^ 3)) = 1 := by
  have h2 : IsUnit (2 : ZMod (p ^ 3)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (p ^ 3)).2
      (Nat.coprime_two_left.2 (hp.odd_of_ne_two (by omega)).pow)
  have hp3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hp4 : ((p : ZMod (p ^ 3)) ^ 2) ^ 2 = 0 := by
    rw [← pow_mul]
    exact pow_eq_zero_of_le (by norm_num) hp3
  have hW : (p : ZMod (p ^ 3)) ^ 2 *
      ∑ k ∈ Ioo 0 p, (k : ZMod (p ^ 3))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 3))⁻¹ = 0 :=
    pow_mul_sum_Ioo_inv_mul_inv_sub_eq_zero hp h5 2
  have hrefl : ∏ k ∈ Ioo 0 p, (1 + p * ((p - k : ℕ) : ZMod (p ^ 3))⁻¹) =
      ∏ k ∈ Ioo 0 p, (1 + p * (k : ZMod (p ^ 3))⁻¹) :=
    prod_Ioo_reflect p fun k ↦ 1 + p * (k : ZMod (p ^ 3))⁻¹
  -- Pairing the factors for `k` and `p - k` shows that the product squares to `1`.
  have hsq : (∏ k ∈ Ioo 0 p, (1 + p * (k : ZMod (p ^ 3))⁻¹)) ^ 2 = 1 := by
    have hpair : ∀ k ∈ Ioo 0 p,
        (1 + p * (k : ZMod (p ^ 3))⁻¹) * (1 + p * ((p - k : ℕ) : ZMod (p ^ 3))⁻¹) =
          1 + (p : ZMod (p ^ 3)) ^ 2 *
            (2 * ((k : ZMod (p ^ 3))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 3))⁻¹)) := by
      intro k hk
      rw [mem_Ioo] at hk
      linear_combination (p : ZMod (p ^ 3)) * inv_add_inv_sub hp hk.1 hk.2 3
    rw [sq]
    nth_rw 2 [← hrefl]
    rw [← prod_mul_distrib, prod_congr rfl hpair, prod_one_add_mul_of_sq_eq_zero _ hp4,
      ← mul_sum, mul_left_comm, hW, mul_zero, add_zero]
  -- The product is `1 + p * b`, and `p` is odd, so it equals `1`.
  obtain ⟨b, hb⟩ : ∃ b, ∏ k ∈ Ioo 0 p, (1 + (p : ZMod (p ^ 3)) * (k : ZMod (p ^ 3))⁻¹) =
      1 + p * b :=
    exists_prod_one_add_mul _ _ _
  rw [hb] at hsq
  rw [natCast_choose_eq_prod_one_add hp 3, hb,
    eq_zero_of_one_add_sq_eq_one h2 (by rw [mul_pow, hp3, zero_mul]) hsq, add_zero]

end Wolstenholme
/-
Copyright (c) 2026 Fahad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fahad
-/



/-!
# Wolstenholme's theorem

This file states the headline results of the project.

For a prime `p ≥ 5`:

* `Wolstenholme.wolstenholmes_theorem`: `C(2p - 1, p - 1) ≡ 1 [MOD p ^ 3]`.
* `Wolstenholme.choose_two_mul_modEq_two`: `C(2p, p) ≡ 2 [MOD p ^ 3]`.
* `Wolstenholme.sq_dvd_harmonic_num`: `p ^ 2` divides the numerator of
  `harmonic (p - 1) = 1 + 1/2 + ... + 1/(p - 1)`.
* `Wolstenholme.two_le_padicValRat_harmonic`: the same fact as `2 ≤ v_p (harmonic (p - 1))`.
* `Wolstenholme.dvd_sum_inv_sq_num`: `p` divides the numerator of `∑_{0 < k < p} 1 / k ^ 2`.

For an odd prime `p`:

* `Wolstenholme.babbages_theorem`: `C(2p - 1, p - 1) ≡ 1 [MOD p ^ 2]`.

The bounds on `p` are sharp. `Wolstenholme.not_choose_modEq_one_three` and
`Wolstenholme.not_sq_dvd_harmonic_num_three` show that `p = 3` fails the binomial and the
harmonic congruences, and `Wolstenholme.not_choose_modEq_one_two` shows that `p = 2` fails
Babbage's congruence.
-/


namespace Wolstenholme

open Finset

variable {p : ℕ}

/-- **Wolstenholme's theorem**: for a prime `p ≥ 5`, `C(2p - 1, p - 1) ≡ 1 [MOD p ^ 3]`. -/
theorem wolstenholmes_theorem (hp : p.Prime) (h5 : 5 ≤ p) :
    (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 3] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
  exact natCast_choose_eq_one_zmod_cube hp h5

/-- For a prime `p ≥ 5`, the central binomial coefficient satisfies
`C(2p, p) ≡ 2 [MOD p ^ 3]`. -/
theorem choose_two_mul_modEq_two (hp : p.Prime) (h5 : 5 ≤ p) :
    (2 * p).choose p ≡ 2 [MOD p ^ 3] := by
  have key : (2 * p).choose p = 2 * (2 * p - 1).choose (p - 1) := by
    have h := Nat.add_one_mul_choose_eq (2 * p - 1) (p - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * p), Nat.sub_add_cancel hp.one_le] at h
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    rw [← h]
    ring
  rw [key]
  simpa using (wolstenholmes_theorem hp h5).mul_left 2

/-- **Babbage's theorem**: for an odd prime `p`, `C(2p - 1, p - 1) ≡ 1 [MOD p ^ 2]`. -/
theorem babbages_theorem (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 2] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
  exact natCast_choose_eq_one_zmod_sq hp hp2

/-- **Wolstenholme's harmonic theorem**: for a prime `p ≥ 5`, `p ^ 2` divides the numerator
of `harmonic (p - 1) = 1 + 1/2 + ... + 1/(p - 1)`. -/
theorem sq_dvd_harmonic_num (hp : p.Prime) (h5 : 5 ≤ p) :
    (p : ℤ) ^ 2 ∣ (harmonic (p - 1)).num := by
  have h := dvd_sum_inv_pow_num (m := 1) ((coprime_factorial_sub_one hp).pow_left 2)
    (by simpa using sum_Ioo_inv_eq_zero hp h5)
  rw [harmonic_sub_one_eq_sum_Ioo]
  simpa using h

/-- The `p`-adic valuation of `harmonic (p - 1)` is at least `2` for a prime `p ≥ 5`. -/
theorem two_le_padicValRat_harmonic (hp : p.Prime) (h5 : 5 ≤ p) :
    2 ≤ padicValRat p (harmonic (p - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hnum : (harmonic (p - 1)).num ≠ 0 := Rat.num_ne_zero.2 (harmonic_pos (by omega)).ne'
  have hden : ¬p ∣ (harmonic (p - 1)).den := fun h ↦
    hp.coprime_iff_not_dvd.1 (coprime_factorial_sub_one hp)
      (h.trans (harmonic_den_dvd_factorial (p - 1)))
  rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd hden, Nat.cast_zero, sub_zero]
  exact_mod_cast ((padicValInt_dvd_iff 2 _).1 (sq_dvd_harmonic_num hp h5)).resolve_left hnum

/-- For a prime `p ≥ 5`, `p` divides the numerator of `∑_{0 < k < p} 1 / k ^ 2`. -/
theorem dvd_sum_inv_sq_num (hp : p.Prime) (h5 : 5 ≤ p) :
    (p : ℤ) ∣ (∑ k ∈ Ioo 0 p, ((k : ℚ) ^ 2)⁻¹).num := by
  have : Fact p.Prime := ⟨hp⟩
  exact dvd_sum_inv_pow_num (coprime_factorial_sub_one hp)
    (sum_Ioo_inv_pow_eq_zero two_ne_zero (by omega))

/-- Wolstenholme's congruence fails for `p = 3`: `C(5, 2) = 10` is not `1` modulo `27`. -/
theorem not_choose_modEq_one_three : ¬(2 * 3 - 1).choose (3 - 1) ≡ 1 [MOD 3 ^ 3] := by
  decide

/-- The harmonic statement fails for `p = 3`: `harmonic 2 = 3 / 2`. -/
theorem not_sq_dvd_harmonic_num_three : ¬(3 : ℤ) ^ 2 ∣ (harmonic (3 - 1)).num := by
  have h : harmonic (3 - 1) = 3 / 2 := by
    rw [show 3 - 1 = 0 + 1 + 1 by norm_num, harmonic_succ, harmonic_succ, harmonic_zero]
    norm_num
  have hnum : (3 / 2 : ℚ).num = 3 := by
    simpa using Rat.num_div_eq_of_coprime (a := 3) (b := 2) (by norm_num) (by decide)
  rw [h, hnum]
  decide

/-- Babbage's congruence fails for `p = 2`: `C(3, 1) = 3` is not `1` modulo `4`. -/
theorem not_choose_modEq_one_two : ¬(2 * 2 - 1).choose (2 - 1) ≡ 1 [MOD 2 ^ 2] := by
  decide

end Wolstenholme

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

end ELSmall
