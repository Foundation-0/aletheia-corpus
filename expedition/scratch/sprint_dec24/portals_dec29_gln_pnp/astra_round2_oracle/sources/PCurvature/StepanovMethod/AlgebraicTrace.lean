import Mathlib

namespace PCurvatureTheory.Stepanov
open Polynomial
open scoped TensorProduct

variable {R L ι : Type} [CommRing R] [IsDomain R] [Field L] [CharZero L] [Algebra R L] [FaithfulSMul R L] [Fintype ι] [DecidableEq ι]

theorem isAlgebraic_of_derivations {y : L} (h : ∀ D : Derivation R L L, D y = 0) : IsAlgebraic R y := by
  by_contra hy
  obtain ⟨t, hyt, ht⟩ := exists_isTranscendenceBasis_superset (R := R) (s := {y}) (algebraicIndependent_unique_type_iff.2 hy)
  let P := MvPolynomial t R
  let v : P →ₐ[R] L := MvPolynomial.aeval (↑)
  let _ : Algebra P L := v.toAlgebra
  have : IsScalarTower R P L := .of_algHom v
  have : FaithfulSMul P L := (faithfulSMul_iff_algebraMap_injective _ _).2 ht.1
  have : Algebra.IsAlgebraic P L := ⟨fun a => (ht.isAlgebraic.isAlgebraic a).of_ringHom_of_comp_eq
    ht.1.aevalEquiv (RingHom.id L) ht.1.aevalEquiv.surjective Function.injective_id rfl⟩
  let _ := FractionRing.liftAlgebra P L
  have : Algebra.IsAlgebraic (FractionRing P) L := .extendScalars (IsFractionRing.injective P _)
  have : CharZero (FractionRing P) := (algebraMap _ L).charZero
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing P) L
  have : Algebra.FormallyEtale P (FractionRing P) := .of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale P L := .comp _ (FractionRing P) _
  let i : t := ⟨y, hyt rfl⟩
  let d : Derivation R P L := (Algebra.linearMap P L).compDer (MvPolynomial.pderiv i)
  have := h ((d.liftKaehlerDifferential.liftBaseChange L ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R P L).symm.toLinearMap).compDer (KaehlerDifferential.D R L))
  rw [show y = algebraMap P L (.X i) from (MvPolynomial.aeval_X ((↑) : t → L) i).symm] at this
  simp [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, d] at this
  exact one_ne_zero ((MvPolynomial.pderiv_X_self i).symm.trans this)

theorem isAlgebraic_of_trace [Module.Flat R L] {Y W : Matrix ι ι L} (hW : W * Y = 1)
    (hY : LinearIndependent R fun k : ι × ι => Y k.1 k.2) {u : ℤ[X]} (hu : (u.map (algebraMap ℤ ℚ)).Separable)
    (h : aeval (∑ k : ι × ι, W k.2 k.1 ⊗ₜ[R] Y k.1 k.2) u = 0) (i j) : IsAlgebraic R (Y i j) := by
  refine isAlgebraic_of_derivations fun D => ?_
  let δ : Derivation R (L ⊗[R] L) (L ⊗[R] L) := .mk' (D.toLinearMap.rTensor L) fun a b => by
    induction a with
    | add a a' h h' => simp only [add_mul, map_add, h, h', smul_eq_mul]; ring
    | tmul a a' =>
      induction b with
      | add b b' h h' => simp only [mul_add, map_add, h, h', smul_eq_mul]; ring
      | tmul b b' => simp [TensorProduct.add_tmul, mul_comm]
  set t := ∑ k : ι × ι, W k.2 k.1 ⊗ₜ[R] Y k.1 k.2
  have h1 : aeval t (derivative u) * δ t = 0 := by
    have := δ.map_aeval (u.map (algebraMap ℤ R)) t
    rw [derivative_map, aeval_map_algebraMap, aeval_map_algebraMap, h, map_zero] at this
    exact this.symm
  have h2 : δ t = 0 := by
    obtain ⟨a, b, e⟩ := hu.map (f := algebraMap ℚ L)
    rw [map_map, ← IsScalarTower.algebraMap_eq] at e
    have := congrArg (aeval t) e
    simp only [map_add, map_mul, derivative_map, aeval_map_algebraMap, h, map_one] at this
    linear_combination aeval t b * h1 - δ t * this
  have h3 (i j) : D (W i j) = 0 :=
    Fintype.linearIndependent_iff.1 (Module.Flat.linearIndependent_one_tmul (S := L) hY) (fun k => D (W k.2 k.1))
      (by simpa [t, δ, TensorProduct.smul_tmul'] using h2) (j, i)
  have h4 : W * Y.map D = 0 := by
    ext i j
    simpa [Matrix.mul_apply, h3, Matrix.one_apply, apply_ite D] using congrArg D (congrFun₂ hW i j)
  have := congrArg (Y * ·) h4
  simp only [← mul_assoc, mul_eq_one_comm.1 hW, one_mul, mul_zero] at this
  exact congrFun₂ this i j

theorem isAlgebraic_of_pairs [Module.Flat R L] {A : Type} [CommRing A] [Algebra R A] (v : A →ₐ[R] L) (inj : Function.Injective v)
    {Y : Matrix ι ι A} (unit : IsUnit Y) (hY : LinearIndependent R fun k : ι × ι => Y k.1 k.2) {u : ℤ[X]}
    (hu : (u.map (algebraMap ℤ ℚ)).Separable) {c : R} (hc : c ≠ 0)
    (h : ∀ (B : Type) [CommRing B] [Algebra R B] [Algebra ℤ B] (a b : A →ₐ[R] B), c • aeval (Y.map a * Y⁻¹.map b).trace u = 0) (i j) :
    IsAlgebraic R (Y i j) := by
  refine (isAlgebraic_algHom_iff v inj).1 (isAlgebraic_of_trace (Y := Y.map v) (W := Y⁻¹.map v) ?_
    (hY.map_injOn v.toLinearMap inj.injOn) hu ?_ i j)
  · rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 unit)]
    simp
  · have := h (L ⊗[R] L) (Algebra.TensorProduct.includeRight.comp v) (Algebra.TensorProduct.includeLeft.comp v)
    rw [← algebraMap_smul L] at this
    simpa [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type] using (smul_eq_zero.1 this).resolve_left (by simpa using hc)

theorem exists_killer (r : ℕ) {m : ℕ} (hm : 0 < m) : ∃ u : ℤ[X], (u.map (algebraMap ℤ ℚ)).Separable ∧
    ∀ (E : Type) [Field E] (s : Multiset E), s.card = r → (∀ z ∈ s, z ^ m = 1) → aeval s.sum u = 0 := by
  let I : Ideal (MvPolynomial (Fin r) ℤ) := .span (Set.range fun i => .X i ^ m - 1)
  obtain ⟨v, hv, h⟩ : IsIntegral ℤ (Ideal.Quotient.mkₐ ℤ I (∑ i, .X i)) := by
    rw [map_sum]
    refine .sum _ fun i _ => .of_pow hm ?_
    rw [← map_pow, show Ideal.Quotient.mkₐ ℤ I (.X i ^ m) = 1 from Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)]
    exact isIntegral_one
  obtain ⟨w, n, h1, h2, h3⟩ := exists_squarefree_dvd_pow_of_ne_zero (hv.map (algebraMap ℤ ℚ)).ne_zero
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hv h2
  have hw : w ∣ u.map (algebraMap ℤ ℚ) := (isUnit_C.2 (leadingCoeff_ne_zero.2 h1.ne_zero).isUnit).dvd_mul_right.1 hu.symm.dvd
  have hd : v ∣ u ^ n := (map_dvd_map (algebraMap ℤ ℚ) (RingHom.injective_int _) hv).1
    (by rw [Polynomial.map_pow]; exact h3.trans (pow_dvd_pow_of_dvd hw n))
  refine ⟨u, (PerfectField.separable_iff_squarefree.2 h1).of_dvd ⟨_, hu.symm⟩, fun E _ s hs hz => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l : List E, l = s := Quot.exists_rep s
  obtain rfl : l.length = r := hs
  let e : MvPolynomial (Fin l.length) ℤ →ₐ[ℤ] E := MvPolynomial.aeval fun i => l[i.1]
  have hI : I ≤ RingHom.ker e := Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simp [e, hz])
  rw [← aeval_def, aeval_algHom_apply] at h
  have h0 := RingHom.mem_ker.1 (hI (Ideal.Quotient.eq_zero_iff_mem.1 h))
  rw [← aeval_algHom_apply, show e (∑ i, .X i) = (l : Multiset E).sum by simp [e]] at h0
  exact eq_zero_of_pow_eq_zero (n := n) (by simpa using aeval_eq_zero_of_dvd_aeval_eq_zero hd h0)

end PCurvatureTheory.Stepanov
