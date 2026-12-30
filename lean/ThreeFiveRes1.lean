import Mathlib

open Polynomial Finset Matrix

namespace ThreeFive

/-- Columns in S divisible by p force p^|S| to divide the determinant. -/
lemma det_dvd_of_cols {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (q : ℤ)
    (S : Finset ι) (hS : ∀ i, ∀ j ∈ S, q ∣ A i j) : q ^ S.card ∣ A.det := by
  set A' : Matrix ι ι ℤ := Matrix.of fun i j => if j ∈ S then A i j / q else A i j
  set d : ι → ℤ := fun j => if j ∈ S then q else 1
  have hA : A = A' * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    by_cases hj : j ∈ S
    · simp [A', d, hj, Int.ediv_mul_cancel (hS i j hj)]
    · simp [A', d, hj]
  have hd : (Matrix.diagonal d).det = q ^ S.card := by
    rw [Matrix.det_diagonal]
    simp only [d]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [hA, Matrix.det_mul, hd]
  exact dvd_mul_left _ _

/-- If the reduction of an integer matrix mod p kills t linearly independent vectors,
then p^t divides its determinant. -/
theorem det_dvd_of_ker {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ) [hp : Fact p.Prime]
    (M : Matrix ι ι ℤ) (t : ℕ) (v : Fin t → (ι → ZMod p)) (hv : LinearIndependent (ZMod p) v)
    (hker : ∀ k, (M.map (Int.cast : ℤ → ZMod p)) *ᵥ v k = 0) :
    (p : ℤ) ^ t ∣ M.det := by
  classical
  set K : Submodule (ZMod p) (ι → ZMod p) := Submodule.span (ZMod p) (Set.range v)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl K
  let bK : Module.Basis (Fin t) (ZMod p) K := Module.Basis.span hv
  let bC := Module.finBasis (ZMod p) C
  let b0 : Module.Basis (Fin t ⊕ Fin (Module.finrank (ZMod p) C)) (ZMod p) (ι → ZMod p) :=
    (bK.prod bC).map (Submodule.prodEquivOfIsCompl K C hC)
  have hcard : Fintype.card (Fin t ⊕ Fin (Module.finrank (ZMod p) C)) = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis b0, Module.finrank_fintype_fun_eq_card]
  let e := Fintype.equivOfCardEq hcard
  let b := b0.reindex e
  have hb_inl : ∀ k, b (e (Sum.inl k)) = v k := by
    intro k
    simp [b, b0, bK, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply]
    exact congrArg Subtype.val (Module.Basis.span_apply hv k)
  -- the basis matrix and its integer lift
  let Vb : Matrix ι ι (ZMod p) := Matrix.of fun i j => b j i
  let Vz : Matrix ι ι ℤ := Matrix.of fun i j => ((Vb i j).val : ℤ)
  have hVmap : Vz.map (Int.cast : ℤ → ZMod p) = Vb := by
    ext i j; simp [Vz]
  have hVdet : IsUnit Vb.det := by
    have h1 : (Pi.basisFun (ZMod p) ι).toMatrix b = Vb := by
      ext i j; simp [Vb, Module.Basis.toMatrix_apply]
    have := (Pi.basisFun (ZMod p) ι).isUnit_det b
    rwa [Module.Basis.det_apply, h1] at this
  have hVdet' : ¬ (p : ℤ) ∣ Vz.det := by
    intro h
    have h0 : ((Vz.det : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
    replace h0 : (Int.castRingHom (ZMod p)) Vz.det = 0 := h0
    rw [RingHom.map_det (Int.castRingHom (ZMod p))] at h0
    have : (Int.castRingHom (ZMod p)).mapMatrix Vz = Vb := hVmap
    rw [this] at h0
    exact hVdet.ne_zero h0
  -- columns e (inl k) of M * Vz are divisible by p
  set S : Finset ι := Finset.univ.image (fun k => e (Sum.inl k))
  have hScard : S.card = t := by
    rw [Finset.card_image_of_injective _ (fun a c h => Sum.inl_injective (e.injective h))]
    simp
  have hcol : ∀ i, ∀ j ∈ S, (p : ℤ) ∣ (M * Vz) i j := by
    intro i j hj
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hm : (((M * Vz) i (e (Sum.inl k)) : ℤ) : ZMod p)
        = ((M.map (Int.cast : ℤ → ZMod p)) * Vb) i (e (Sum.inl k)) := by
      rw [← hVmap, Matrix.mul_apply, Matrix.mul_apply]
      push_cast
      simp [Matrix.map_apply]
    rw [hm, Matrix.mul_apply]
    have := congrFun (hker k) i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp [Vb, hb_inl]
  have hdiv := det_dvd_of_cols (M * Vz) (p : ℤ) S hcol
  rw [hScard, Matrix.det_mul] at hdiv
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  have hcop : IsCoprime ((p : ℤ) ^ t) Vz.det :=
    IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpr).2 hVdet')
  exact hcop.dvd_of_dvd_mul_right hdiv


/-- Distinct common roots: the product of (X - a) over R divides both reductions. -/
lemma prod_dvd_of_roots {K : Type*} [Field K] (P : K[X]) (R : Finset K) (hR : ∀ a ∈ R, P.eval a = 0) :
    (R.val.map (fun a => X - C a)).prod ∣ P := by
  by_cases hP : P = 0
  · rw [hP]; exact dvd_zero _
  rw [Multiset.prod_X_sub_C_dvd_iff_le_roots hP, Multiset.le_iff_subset R.nodup]
  intro a ha
  exact (mem_roots hP).2 (hR a ha)

lemma mem_degreeLT_of_natDegree {K : Type*} [Field K] {P : K[X]} {k : ℕ} (h : P.natDegree < k) :
    P ∈ degreeLT K k := by
  rw [mem_degreeLT]
  exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h)

/-- Lemma 2 (divisibility form): if the reduction of F mod p is nonzero, and R is a set of t
distinct common roots of F and G mod p, then p^t divides Res(F, G). -/
theorem lemma2_dvd (p : ℕ) [hp : Fact p.Prime] (F G : ℤ[X])
    (hF : F.map (Int.castRingHom (ZMod p)) ≠ 0) (R : Finset (ZMod p))
    (hR : ∀ a ∈ R, (F.map (Int.castRingHom (ZMod p))).eval a = 0 ∧
      (G.map (Int.castRingHom (ZMod p))).eval a = 0) :
    (p : ℤ) ^ R.card ∣ resultant F G := by
  classical
  set φ := Int.castRingHom (ZMod p)
  set Fb := F.map φ
  set Gb := G.map φ
  set m := F.natDegree
  set n := G.natDegree
  set t := R.card
  set h : (ZMod p)[X] := (R.val.map (fun a => X - C a)).prod
  have hmon : h.Monic := monic_multiset_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
  have hdeg : h.natDegree = t := by
    rw [natDegree_multiset_prod_X_sub_C_eq_card]; rfl
  obtain ⟨F1, hF1⟩ := prod_dvd_of_roots Fb R (fun a ha => (hR a ha).1)
  obtain ⟨G1, hG1⟩ := prod_dvd_of_roots Gb R (fun a ha => (hR a ha).2)
  have hF1ne : F1 ≠ 0 := by rintro rfl; exact hF (by rw [hF1, mul_zero])
  have hfm : Fb.natDegree ≤ m := natDegree_map_le
  have hgn : Gb.natDegree ≤ n := natDegree_map_le
  have hF1deg : F1.natDegree + t ≤ m := by
    have := natDegree_mul hmon.ne_zero hF1ne
    rw [← hF1, hdeg] at this; omega
  have hG1deg : G1 ≠ 0 → G1.natDegree + t ≤ n := by
    intro hG1ne
    have := natDegree_mul hmon.ne_zero hG1ne
    rw [← hG1, hdeg] at this; omega
  -- kernel elements (X^i F1, -X^i G1), i < t
  have hmemF : ∀ i : Fin t, X ^ (i : ℕ) * F1 ∈ degreeLT (ZMod p) m := by
    intro i
    apply mem_degreeLT_of_natDegree
    calc (X ^ (i : ℕ) * F1).natDegree ≤ (X ^ (i : ℕ) : (ZMod p)[X]).natDegree + F1.natDegree :=
          natDegree_mul_le
      _ ≤ (i : ℕ) + F1.natDegree := by gcongr; exact natDegree_X_pow_le _
      _ < m := by have := i.2; omega
  have hmemG : ∀ i : Fin t, -(X ^ (i : ℕ) * G1) ∈ degreeLT (ZMod p) n := by
    intro i
    by_cases hG1ne : G1 = 0
    · rw [hG1ne, mul_zero, neg_zero]; exact Submodule.zero_mem _
    apply Submodule.neg_mem
    apply mem_degreeLT_of_natDegree
    have := hG1deg hG1ne
    calc (X ^ (i : ℕ) * G1).natDegree ≤ (X ^ (i : ℕ) : (ZMod p)[X]).natDegree + G1.natDegree :=
          natDegree_mul_le
      _ ≤ (i : ℕ) + G1.natDegree := by gcongr; exact natDegree_X_pow_le _
      _ < n := by have := i.2; omega
  let x : Fin t → (ZMod p)[X]_m × (ZMod p)[X]_n := fun i => (⟨_, hmemF i⟩, ⟨_, hmemG i⟩)
  have hx0 : ∀ i, sylvesterMap Fb Gb hfm hgn (x i) = 0 := by
    intro i
    ext1
    simp only [sylvesterMap_apply_coe, x, ZeroMemClass.coe_zero]
    rw [hF1, hG1]; ring
  have hxli : LinearIndependent (ZMod p) x := by
    let l : (ZMod p)[X]_m × (ZMod p)[X]_n →ₗ[ZMod p] (ZMod p)[X] :=
      (degreeLT (ZMod p) m).subtype ∘ₗ LinearMap.fst _ _ _
    apply LinearIndependent.of_comp l
    have hmono : LinearIndependent (ZMod p) (fun i : Fin t => (X ^ (i : ℕ) : (ZMod p)[X])) := by
      have := (basisMonomials (ZMod p)).linearIndependent.comp _ (Fin.val_injective (n := t))
      convert this using 1
      ext1 i; simp [coe_basisMonomials, X_pow_eq_monomial]
    have hker : LinearMap.ker (LinearMap.mulRight (ZMod p) F1) = ⊥ :=
      LinearMap.ker_eq_bot.2 (mul_left_injective₀ hF1ne)
    convert hmono.map' _ hker using 1
    ext1 i; simp [l, x]
  set b₁ := ((degreeLT.basis (ZMod p) m).prod (degreeLT.basis (ZMod p) n)).reindex finSumFinEquiv
  set b₂ := degreeLT.basis (ZMod p) (m + n)
  let v : Fin t → (Fin (m + n) → ZMod p) := fun i => b₁.repr (x i)
  have hvli : LinearIndependent (ZMod p) v :=
    hxli.map' b₁.equivFun.toLinearMap (LinearEquiv.ker _)
  have hres : resultant F G = (sylvester F G m n).det := rfl
  rw [hres]
  apply det_dvd_of_ker p (sylvester F G m n) t v hvli
  intro k
  have hmat : (sylvester F G m n).map (Int.cast : ℤ → ZMod p) = sylvester Fb Gb m n := by
    rw [sylvester_map_map]; rfl
  rw [hmat, ← toMatrix_sylvesterMap' Fb Gb hfm hgn]
  show _ *ᵥ ⇑(b₁.repr (x k)) = 0
  rw [LinearMap.toMatrix_mulVec_repr, hx0, map_zero]
  rfl

end ThreeFive

#print axioms ThreeFive.det_dvd_of_cols
#print axioms ThreeFive.det_dvd_of_ker
#print axioms ThreeFive.lemma2_dvd
