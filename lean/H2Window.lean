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


/-! ## Claim 1 of iterated-harmonic/long-window (the window p - 1 <= n <= p r(p) - 1)

Written 1 Jan 2027 for this project. Everything above this line is copied unchanged from
lean/ELThree.lean (lines 1-634): the Wolstenholme proofs (fahad-96/wolstenholme-zolotarev, Apache-2.0,
see the note at the top) and `ELSmall.U`, `ELSmall.U_pint` (the block decomposition, Lemma 0).

`h2 n` below is `h 2 n` of IKKNIGHT/S1-Proofs (Problems/IteratedHarmonic/Defs.lean) and of
sashwathsk2588/conjecture-proofs (ConjectureProofs/IteratedHarmonic/Basic.lean): there
`h 2 n = ∑_{k ∈ Icc 1 n} 1 / W 1 k` with `W 1 k = k * h 1 k` and `h 1 k = ∑_{i ∈ Icc 1 k} 1 / i = H_k`.
Here Mathlib's `harmonic k` is used for `H_k`. No code is copied from those two repositories (neither
states a licence); the window lemma of S1-Proofs (`h2_not_int_window`, p - 1 <= n <= 2p - 1) is the case
r(p) >= 2 of `claim1_not_int` (see `two_le_r`). -/

end ELSmall

namespace H2Window

open Finset

variable {p : ℕ}

/-- `h2 n = ∑_{k=1}^n 1 / (k H_k)`. -/
def h2 (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, 1 / ((k : ℚ) * harmonic k)

/-- Lemma 0': `p - 1` is in `J_p` for every odd prime `p` (Wolstenholme for `p >= 5`, `H_2 = 3/2`). -/
theorem J_pm1 (hp : p.Prime) (hp2 : p ≠ 2) : 0 < p - 1 ∧ (p : ℤ) ∣ (harmonic (p - 1)).num := by
  have h2le := hp.two_le
  refine ⟨by omega, ?_⟩
  by_cases h5 : 5 ≤ p
  · exact (dvd_pow_self (p : ℤ) two_ne_zero).trans (Wolstenholme.sq_dvd_harmonic_num hp h5)
  · have h3 : p = 3 := by
      interval_cases p <;> first | rfl | exact absurd rfl hp2 | norm_num at hp
    subst h3
    have h : harmonic (3 - 1) = 3 / 2 := by
      rw [show 3 - 1 = 0 + 1 + 1 by norm_num, harmonic_succ, harmonic_succ, harmonic_zero]
      norm_num
    have hnum : (3 / 2 : ℚ).num = 3 := by
      simpa using Rat.num_div_eq_of_coprime (a := 3) (b := 2) (by norm_num) (by decide)
    rw [h, hnum]
    norm_num

theorem exists_J (hp : p.Prime) (hp2 : p ≠ 2) : ∃ r, 0 < r ∧ (p : ℤ) ∣ (harmonic r).num :=
  ⟨p - 1, J_pm1 hp hp2⟩

/-- `r p`: the least `r >= 1` with `p` dividing the numerator of `H_r`. -/
def r (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : ℕ := Nat.find (exists_J hp hp2)

lemma r_pos (hp : p.Prime) (hp2 : p ≠ 2) : 0 < r p hp hp2 := (Nat.find_spec (exists_J hp hp2)).1

lemma r_dvd (hp : p.Prime) (hp2 : p ≠ 2) : (p : ℤ) ∣ (harmonic (r p hp hp2)).num :=
  (Nat.find_spec (exists_J hp hp2)).2

lemma r_le (hp : p.Prime) (hp2 : p ≠ 2) : r p hp hp2 ≤ p - 1 := Nat.find_min' _ (J_pm1 hp hp2)

/-- `r p >= 2` since `H_1 = 1`; so the window below contains the window `p - 1 <= n <= 2p - 1`. -/
lemma two_le_r (hp : p.Prime) (hp2 : p ≠ 2) : 2 ≤ r p hp hp2 := by
  have h1 := r_pos hp hp2
  by_contra h
  have e : r p hp hp2 = 1 := by omega
  have hd := r_dvd hp hp2
  have h1 : harmonic 1 = 1 := by simp [harmonic]
  rw [e, h1, Rat.num_one] at hd
  have h3 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) hd
  exact hp.one_lt.ne' (by exact_mod_cast h3)

lemma not_dvd_den_of_lt (hp : p.Prime) {m : ℕ} (hm : m < p) : ¬ p ∣ (harmonic m).den := fun h =>
  absurd (hp.dvd_factorial.mp (h.trans (Wolstenholme.harmonic_den_dvd_factorial m))) (by omega)

lemma v_nonneg_of_den (hp : p.Prime) {q : ℚ} (hq : ¬ p ∣ q.den) : 0 ≤ padicValRat p q := by
  rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd hq]
  simp

/-- `v_p(H_m) = 0` for `1 <= m < r(p)`. -/
lemma v_H_zero (hp : p.Prime) (hp2 : p ≠ 2) {m : ℕ} (hm1 : 0 < m) (hmr : m < r p hp hp2) :
    padicValRat p (harmonic m) = 0 := by
  have hnd : ¬ (p : ℤ) ∣ (harmonic m).num := fun h => Nat.find_min (exists_J hp hp2) hmr ⟨hm1, h⟩
  have hml : m < p := by have := r_le hp hp2; omega
  rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd (not_dvd_den_of_lt hp hml),
    padicValInt.eq_zero_of_not_dvd hnd]
  simp

/-- `v_p(H_k) = -1` for `p <= k < p r(p)`. -/
lemma v_H_block (hp : p.Prime) (hp2 : p ≠ 2) {k : ℕ} (hpk : p ≤ k) (hk : k < p * r p hp hp2) :
    padicValRat p (harmonic k) = -1 := by
  haveI := Fact.mk hp
  have := hp.pos
  have hm1 : 0 < k / p := Nat.div_pos hpk hp.pos
  have hmr : k / p < r p hp hp2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [mul_comm]; exact hk)
  have hHm := v_H_zero hp hp2 hm1 hmr
  have hHm0 : harmonic (k / p) ≠ 0 := (harmonic_pos hm1.ne').ne'
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hA0 : harmonic (k / p) / p ≠ 0 := div_ne_zero hHm0 hp0
  have hA : padicValRat p (harmonic (k / p) / p) = -1 := by
    rw [padicValRat.div hHm0 hp0, hHm, padicValRat.self hp.one_lt]
    norm_num
  have hsplit : harmonic k = harmonic (k / p) / p + ELSmall.U p k := by
    unfold ELSmall.U; ring
  have hU := v_nonneg_of_den hp (ELSmall.U_pint hp k)
  have hk0 : harmonic k ≠ 0 := (harmonic_pos (by omega)).ne'
  by_cases hU0 : ELSmall.U p k = 0
  · rw [hsplit, hU0, add_zero, hA]
  · rw [hsplit, padicValRat.add_eq_of_lt (by rw [← hsplit]; exact hk0) hA0 hU0 (by rw [hA]; omega),
      hA]

lemma v_k_le (hp : p.Prime) {k : ℕ} (hk0 : 0 < k) (hk : k < p ^ 2) : padicValRat p k ≤ 1 := by
  haveI := Fact.mk hp
  rw [padicValRat.of_nat]
  -- at this Mathlib pin `padicValRat.of_nat` and `padicValNat_dvd_iff_le` are stated with `multiplicity`
  have hlt : multiplicity p k < 2 := by
    by_contra h
    have hd : p ^ 2 ∣ k := (padicValNat_dvd_iff_le hk0.ne').mpr (by omega)
    exact absurd (Nat.le_of_dvd hk0 hd) (not_le.mpr hk)
  exact_mod_cast (show multiplicity p k ≤ 1 by omega)

/-- The terms `1/(k H_k)` with `p <= k < p r(p)` are `p`-integral. -/
lemma v_term (hp : p.Prime) (hp2 : p ≠ 2) {k : ℕ} (hpk : p ≤ k) (hk : k < p * r p hp hp2) :
    0 ≤ padicValRat p (1 / ((k : ℚ) * harmonic k)) := by
  haveI := Fact.mk hp
  have hpos := hp.pos
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hH0 : harmonic k ≠ 0 := (harmonic_pos (by omega)).ne'
  have hlt : p * r p hp hp2 < p ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left p (r_le hp hp2))
      (by rw [sq]; exact Nat.mul_lt_mul_of_pos_left (by omega) hpos)
  rw [one_div, padicValRat.inv, padicValRat.mul hk0 hH0, v_H_block hp hp2 hpk hk]
  have := v_k_le hp (by omega) (hk.trans hlt)
  linarith

lemma nn_add (hp : p.Prime) {x y : ℚ} (hx : 0 ≤ padicValRat p x) (hy : 0 ≤ padicValRat p y) :
    0 ≤ padicValRat p (x + y) := by
  haveI := Fact.mk hp
  rcases eq_or_ne (x + y) 0 with h | h
  · simp [h]
  · exact (le_min hx hy).trans (padicValRat.min_le_padicValRat_add h)

lemma h2_succ (n : ℕ) : h2 (n + 1) = h2 n + 1 / (((n + 1 : ℕ) : ℚ) * harmonic (n + 1)) := by
  unfold h2
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma h2_pos {n : ℕ} (hn : 1 ≤ n) : 0 < h2 n :=
  Finset.sum_pos (fun k hk => by
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hkq : (0 : ℚ) < k := by exact_mod_cast hk1
      exact one_div_pos.mpr (mul_pos hkq (harmonic_pos (by omega))))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩

lemma v_diff (hp : p.Prime) (hp2 : p ≠ 2) (d : ℕ) (hd : p - 1 + d ≤ p * r p hp hp2 - 1) :
    0 ≤ padicValRat p (h2 (p - 1 + d) - h2 (p - 1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have e : h2 (p - 1 + (d + 1)) - h2 (p - 1) = (h2 (p - 1 + d) - h2 (p - 1)) +
        1 / (((p - 1 + d + 1 : ℕ) : ℚ) * harmonic (p - 1 + d + 1)) := by
      rw [show p - 1 + (d + 1) = p - 1 + d + 1 by omega, h2_succ]; ring
    rw [e]
    have := hp.two_le
    exact nn_add hp (ih (by omega)) (v_term hp hp2 (by omega) (by omega))

/-- **Claim 1.** For an odd prime `p` with `v_p(h2(p-1)) < 0`, `v_p(h2 n) = v_p(h2(p-1))` for
every `p - 1 <= n <= p r(p) - 1`. -/
theorem claim1 (hp : p.Prime) (hp2 : p ≠ 2) (hgood : padicValRat p (h2 (p - 1)) < 0) (n : ℕ)
    (hn1 : p - 1 ≤ n) (hn2 : n ≤ p * r p hp hp2 - 1) :
    padicValRat p (h2 n) = padicValRat p (h2 (p - 1)) := by
  haveI := Fact.mk hp
  have := hp.two_le
  have hD := v_diff hp hp2 (n - (p - 1)) (by omega)
  rw [show p - 1 + (n - (p - 1)) = n by omega] at hD
  have hA0 : h2 (p - 1) ≠ 0 := fun h => by simp [h] at hgood
  by_cases hD0 : h2 n - h2 (p - 1) = 0
  · rw [sub_eq_zero.mp hD0]
  · have e : h2 n = h2 (p - 1) + (h2 n - h2 (p - 1)) := by ring
    rw [e, padicValRat.add_eq_of_lt (by rw [← e]; exact (h2_pos (by omega)).ne') hA0 hD0 (by omega)]

/-- **Corollary.** `h2 n` is not an integer in that window. -/
theorem claim1_not_int (hp : p.Prime) (hp2 : p ≠ 2) (hgood : padicValRat p (h2 (p - 1)) < 0)
    (n : ℕ) (hn1 : p - 1 ≤ n) (hn2 : n ≤ p * r p hp hp2 - 1) : ¬ ∃ z : ℤ, h2 n = z := by
  rintro ⟨z, hz⟩
  have h := claim1 hp hp2 hgood n hn1 hn2
  rw [hz, padicValRat.of_int] at h
  omega

end H2Window

#print axioms H2Window.claim1
#print axioms H2Window.claim1_not_int
#print axioms H2Window.two_le_r
