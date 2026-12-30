import Mathlib

/-!
Eswarathasan-Levine step formula, core congruence (our 27 Dec 2026 derivation).

Work in R = ZMod (p^2). Hu N is the sum of 1/k over 1 <= k <= N with p not dividing k (the "unit part" H*(N)
of Eswarathasan-Levine (2.1)). Given Wolstenholme's congruences for p (sum of 1/k for k < p is 0 mod p^2, and
sum of 1/k^2 for k < p is 0 mod p), we prove

    H*(p m + r) = H(r) - p m H2(r)   (mod p^2)    for every m and every r < p.

With EL (2.2), H(pm+r) = H*(pm+r) + H(m)/p, this gives H_n = x_m + H(r) - p m H2(r) (mod p^2), x_m = H(m)/p,
from which the child-type formula h' = h2 + (H_r + h)/p - (m mod p) H2_r (mod p) is read off digit by digit.
-/

open Finset

namespace EL

variable (p : ℕ) [hp : Fact p.Prime]

def u (k : ℕ) : ZMod (p ^ 2) := if p ∣ k then 0 else ((k : ZMod (p ^ 2)))⁻¹

def Hu (N : ℕ) : ZMod (p ^ 2) := ∑ i ∈ range N, u p (i + 1)

def H (r : ℕ) : ZMod (p ^ 2) := ∑ i ∈ range r, ((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹

def H2 (r : ℕ) : ZMod (p ^ 2) := ∑ i ∈ range r, (((i + 1 : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2

lemma p_sq_zero : ((p : ZMod (p ^ 2))) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

lemma inv_eq_of_mul_one {x y : ZMod (p ^ 2)} (h : x * y = 1) : x⁻¹ = y := by
  have hu : IsUnit x := ⟨⟨x, y, h, by rw [mul_comm]; exact h⟩, rfl⟩
  calc x⁻¹ = x⁻¹ * (x * y) := by rw [h, mul_one]
    _ = (x⁻¹ * x) * y := by ring
    _ = y := by rw [ZMod.inv_mul_of_unit x hu, one_mul]

lemma unit_of_not_dvd {k : ℕ} (hk : ¬ p ∣ k) :
    (k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))⁻¹ = 1 := by
  apply ZMod.mul_inv_of_unit
  rw [ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right 2 (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hk))

/-- 1/(p j + k) = 1/k - p j / k^2  (mod p^2) when p does not divide k. -/
lemma shift (j k : ℕ) (hk : ¬ p ∣ k) :
    (((p * j + k : ℕ)) : ZMod (p ^ 2))⁻¹
      = (k : ZMod (p ^ 2))⁻¹ - (p : ZMod (p ^ 2)) * j * ((k : ZMod (p ^ 2))⁻¹) ^ 2 := by
  apply inv_eq_of_mul_one
  have ha := unit_of_not_dvd p hk
  have h2 := p_sq_zero p
  push_cast
  linear_combination (1 - (p : ZMod (p ^ 2)) * j * (k : ZMod (p ^ 2))⁻¹) * ha
    - (j : ZMod (p ^ 2)) ^ 2 * ((k : ZMod (p ^ 2))⁻¹) ^ 2 * h2

lemma tail (m r : ℕ) (hr : r < p) :
    Hu p (p * m + r) = Hu p (p * m) + H p r - (p : ZMod (p ^ 2)) * m * H2 p r := by
  induction r with
  | zero => simp [H, H2]
  | succ r ih =>
    have hr' : r < p := by omega
    have hnd : ¬ p ∣ (r + 1) := Nat.not_dvd_of_pos_of_lt (by omega) hr
    have hnd' : ¬ p ∣ (p * m + (r + 1)) := by
      rwa [Nat.dvd_add_right (dvd_mul_right p m)]
    have hs := shift p m (r + 1) hnd
    rw [show p * m + (r + 1) = (p * m + r) + 1 by omega]
    simp only [Hu, H, H2, sum_range_succ] at ih ⊢
    rw [ih hr']
    simp only [u, if_neg (show ¬ p ∣ (p * m + r + 1) by simpa [Nat.add_assoc] using hnd')]
    rw [show (p * m + r + 1) = p * m + (r + 1) by omega, hs]
    ring

lemma block (hW1 : H p (p - 1) = 0) (hW2 : (p : ZMod (p ^ 2)) * H2 p (p - 1) = 0) (m : ℕ) :
    Hu p (p * m) = 0 := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  induction m with
  | zero => simp [Hu]
  | succ m ih =>
    have e : p * (m + 1) = (p * m + (p - 1)) + 1 := by rw [Nat.mul_succ]; omega
    have hlast : u p (p * m + (p - 1) + 1) = 0 := by
      simp only [u]; rw [← e]; simp
    rw [e]
    simp only [Hu, sum_range_succ] at ih ⊢
    rw [hlast, add_zero]
    have t := tail p m (p - 1) (by omega)
    simp only [Hu] at t
    rw [t, ih, hW1]
    linear_combination (-(m : ZMod (p ^ 2))) * hW2

/-- The core congruence behind the step formula. -/
theorem step (hW1 : H p (p - 1) = 0) (hW2 : (p : ZMod (p ^ 2)) * H2 p (p - 1) = 0)
    (m r : ℕ) (hr : r < p) :
    Hu p (p * m + r) = H p r - (p : ZMod (p ^ 2)) * m * H2 p r := by
  rw [tail p m r hr, block p hW1 hW2 m, zero_add]

end EL

#print axioms EL.step
