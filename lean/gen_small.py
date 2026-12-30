# Writes ELSmall.lean: machine-checked J_3 = {2, 7, 22} and J_5 = {4, 20, 24}.
from fractions import Fraction

def H(n):
    return sum(Fraction(1, k) for k in range(1, n + 1))

def fact(n):
    h = H(n)
    return f"""lemma h{n} : harmonic {n} = ({h.numerator} : ℤ) / ({h.denominator} : ℤ) := by
  simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma num{n} : (harmonic {n}).num = {h.numerator} := by
  rw [h{n}]; exact Rat.num_div_eq_of_coprime (by norm_num) (by norm_num)
"""

HEAD = r'''import Mathlib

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

'''

DONE = set()
def block(p, members, bad=False):
    need = set(range(1, p)) | set(members) | {p*m + r for m in members for r in range(p)}
    s = "".join(fact(n) for n in sorted(need - DONE))
    DONE.update(need)
    if bad:  # must-fail control: drop the last member from the claimed set
        members = members[:-1]
    goal = " ∨ ".join(f"n = {m}" for m in members)
    def leaf(n):
        return "simp" if n in members else f"(rw [num{n}] at h; norm_num at h)"
    s += f"""
theorem J{p}_sub (n : ℕ) (hn : 1 ≤ n) (h : (({p} : ℕ) : ℤ) ∣ (harmonic n).num) : {goal} := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < {p}
    · interval_cases n
"""
    for r in range(1, p):
        s += f"      · {leaf(r)}\n"
    s += f"""    · have hm := parent (by norm_num) n h
      have hm1 : 1 ≤ n / {p} := by omega
      have hmn : n / {p} < n := by omega
      rcases ih (n / {p}) hmn hm1 hm with {" | ".join("hr" for _ in members)}
"""
    for m in members:
        ch = [p*m + r for r in range(p)]
        s += f"      · have hc : {' ∨ '.join(f'n = {c}' for c in ch)} := by omega\n"
        s += f"        rcases hc with {' | '.join('rfl' for _ in ch)}\n"
        for c in ch:
            s += f"        · {leaf(c)}\n"
    s += f"""
theorem J{p}_mem (n : ℕ) (h : {goal}) : (({p} : ℕ) : ℤ) ∣ (harmonic n).num := by
  rcases h with {" | ".join("rfl" for _ in members)} <;> simp only [{", ".join(f"num{m}" for m in members)}] <;> norm_num

/-- J_{p} exactly, for n >= 1. -/
theorem J{p} (n : ℕ) (hn : 1 ≤ n) : (({p} : ℕ) : ℤ) ∣ (harmonic n).num ↔ ({goal}) :=
  ⟨J{p}_sub n hn, J{p}_mem n⟩

#print axioms J{p}
"""
    return s

if __name__ == "__main__":
    import sys
    out = HEAD
    bad = len(sys.argv) > 2
    out += "#print axioms parent\n" + block(3, [2, 7, 22], bad) + ("" if bad else block(5, [4, 20, 24]))
    open(sys.argv[1], "w", encoding="utf-8").write(out + "\nend ELSmall\n")
