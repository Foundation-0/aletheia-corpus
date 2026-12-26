/- Reading edition
Uses density of point multiples and descent of linear equations to realize theta forms and
prescribed coordinates over a Galois extension of bounded degree.
-/

import P.Periods.T.ThetaSectionRelationsAndOrbitHeights
import P.Periods.B.BoundedGaloisThetaFieldExtension
import P.Periods.D.DensePointPolynomialVanishing

namespace PeriodLatticeRealization

open Transcendence.K AbelianVarietyGalois Module

variable {K : ComplexSubfield} [NumberField K] {A : AbelianVariety3 K} {σ : K →+* ℂ} {g k N m d : ℕ}

open Matrix MvPolynomial CategoryTheory

private theorem exists_linear_solution_descent {L ι : Type} [Field L] (i : L →+* ℂ) {z : ι → Fin m → L} {y : ι → L} {c : Fin m → ℂ}
    (h : ∀ j, ∑ l, c l * i (z j l) = i (y j)) : ∃ x : Fin m → L, ∀ j, ∑ l, x l * z j l = y j := by
  have := mt (diagonalEqualizer.K.Determinant4.linear_relations_map_iff i (fun _ : ι => True) (fun (o : Option (Fin m)) j => o.elim (y j) (z j))
    fun o => o.elim 1 0).2 fun k => by
      simpa using k (fun o => o.elim (-1) c) fun j _ => by simp [h]
  simp only [not_forall] at this
  obtain ⟨x, hx, x₀⟩ := this
  have x₀ : x none ≠ 0 := by simpa using x₀
  refine ⟨fun l => -(x none)⁻¹ * x (some l), fun j => ?_⟩
  have := hx j trivial
  simp only [Fintype.sum_option, Option.elim] at this
  simp only [mul_assoc, ← Finset.mul_sum, ← neg_eq_iff_add_eq_zero.2 this]
  field_simp

private theorem exists_matrix_descent_of_galois_eigen {L ι β : Type} [Field L] (i : L →+* ℂ) {z : ι → Fin m → L} {C : Matrix β (Fin m) ℂ} {o : ι}
    (ne : C *ᵥ (i ∘ z o) ≠ 0) (h : ∀ τ : RingAut ℂ, (∀ x, τ (i x) = i x) →
      ∃ t : ℂ, ∀ j, C.map τ *ᵥ (i ∘ z j) = t • C *ᵥ (i ∘ z j)) :
    ∃ (M : Matrix β (Fin m) L) (f : ℂ), ∀ j, C *ᵥ (i ∘ z j) = f • M.map i *ᵥ (i ∘ z j) := by
  obtain ⟨b₀, hb⟩ := Function.ne_iff.1 ne
  choose _ y hy using fun j b => Transcendence.K.mem_base_of_galois_fixed 1 i.fieldRange
    (x := (C *ᵥ (i ∘ z j)) b / (C *ᵥ (i ∘ z o)) b₀) fun τ hτ => by
      obtain ⟨t, ht⟩ := h τ fun x => hτ _ ⟨x, rfl⟩
      have e (j b) : τ ((C *ᵥ (i ∘ z j)) b) = t * (C *ᵥ (i ∘ z j)) b := by
        refine Eq.trans ?_ (congrFun (ht j) b)
        simp [mulVec, dotProduct, fun x => hτ _ ⟨x, rfl⟩]
      rw [map_div₀, e, e]
      exact mul_div_mul_left _ _ fun t₀ => hb (τ.injective (by simp [e, t₀]))
  choose M hM using fun b => exists_linear_solution_descent i (y := (y · b)) (z := z)
    (c := fun l => C b l / (C *ᵥ (i ∘ z o)) b₀) fun j => by
      simp [hy, mulVec, dotProduct, Finset.sum_div, div_mul_eq_mul_div]
  refine ⟨of M, (C *ᵥ (i ∘ z o)) b₀, fun j => funext fun b => ?_⟩
  have : (of M).map i *ᵥ (i ∘ z j) = fun b => i (y j b) := funext fun b => by
    simp [← hM, mulVec, dotProduct]
  rw [this, Pi.smul_apply, hy, one_pow, pow_one, smul_eq_mul, mul_div_cancel₀ _ hb]

private theorem exists_homogeneous_dot_product (w : Fin m → ℂ) :
    ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous 1 ∧ ∀ x, eval x Q = w ⬝ᵥ x :=
  ⟨∑ l, C (w l) * X l, IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _, fun x => by simp [dotProduct]⟩

namespace ThetaUniformization3

variable (X : ThetaUniformization3 A σ g k N m)

private def toProjectiveCoordCover7 : Torsion5.ProjectiveCoordCover A.X (Fin m) :=
  let c := X.toChartAtlas
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

omit [NumberField K] in
private theorem exists_unit_coords {R : Type} [Field R] (ψ : R →+* ℂ) {P} {y : Fin m → R} (h : X.toChartAtlas.IsChartCoordinates P y) {x}
    (e : (X.exp (X.linear *ᵥ remaining_condition X.Ω x)).schemeHom = specMap2 ψ ≫ P) : ∃ u : ℂ, u ≠ 0 ∧ (X.form · x) = u • ψ ∘ y := by
  obtain ⟨u, hu⟩ := (Torsion5.ProjectiveCoordCover.FieldInequalityAt.smul X.toProjectiveCoordCover7 (Torsion5.ProjectiveCoordCover.FieldInequalityAt.map X.toProjectiveCoordCover7 ψ h)).1 (e ▸ X.unitFactor2 x)
  exact ⟨u, u.ne_zero, hu⟩

omit [NumberField K] in
private theorem exp_mul_integral_period_eq_zero (l) : X.exp (X.linear *ᵥ remaining_condition X.Ω ((k : ℝ) • localShiftPoint l)) = 0 := by
  rw [periodMap_smul, mulVec_smul, Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul, map_nsmul]
  exact X.exponent _ ⟨Sum.elim l.1 l.2, (diagonalEqualizer.stepFiber.period_map_int_eq_fromCols_mulVec X.Ω (Sum.elim l.1 l.2)).symm⟩

omit [NumberField K] in
private theorem form_quasiperiodic (l) : IsWeightedAutomorphic (2 * k) X.Ω (N ^ 2) (X.form l) :=
  ⟨X.isSection4 l, fun v => X.periodic l _ (by
    rw [← X.exp_mul_integral_period_eq_zero (2 • v)]
    congr 3
    ext <;> simp [localShiftPoint] <;> ring)⟩

omit [NumberField K] in
private theorem is_section_dot_product_forms (w : Fin m → ℂ) : IsWeightedAutomorphic (2 * k) X.Ω (N ^ 2) fun x => w ⬝ᵥ (X.form · x) := by
  obtain ⟨Q, hQ, e⟩ := exists_homogeneous_dot_product w
  simpa only [e, one_mul] using IsWeightedAutomorphic.isSection_eval_homogeneous2 X.form_quasiperiodic hQ

omit [NumberField K] in
private theorem exists_period_preimage (Q : CoordinateFamily A σ) : ∃ x, X.exp (X.linear *ᵥ remaining_condition X.Ω x) = Q := by
  obtain ⟨v, rfl⟩ := X.uniformization2.surj Q
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 X.det_ne_zero.isUnit) v
  obtain ⟨R, hR⟩ := X.siegelProof.exists_differential_equiv_rat
  obtain ⟨x, rfl⟩ := R.surjective w
  exact ⟨x, by rw [hR]⟩

private theorem eval_eq_zero_of_multiples {P : CoordinateFamily A (RingHom.id K)} (dense : HasDenseMultiples P) {a : V (Fin g)}
    (mor : ∀ n : ℕ, (X.exp (X.linear *ᵥ remaining_condition X.Ω (n • a))).schemeHom = specMap2 σ ≫ (n • P).schemeHom) {Q : MvPolynomial (Fin m) ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) (zero : ∀ j : ℕ, eval (X.form · (j • a)) Q = 0) (x) : eval (X.form · x) Q = 0 := by
  choose f hf e using X.isSection4
  obtain ⟨R, hR⟩ := X.siegelProof.exists_differential_equiv_rat
  let W := (X.linear.toLinearEquiv' (X.linear.invertibleOfIsUnitDet X.det_ne_zero.isUnit)).toContinuousLinearEquiv
  have value (x) : ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · x) = κ • fun l => f l (W.symm (W (remaining_condition X.Ω x))) :=
    ⟨_, ex_ne_zero2 _, funext fun l => by rw [W.symm_apply_apply]; exact e l x⟩
  have co (v) : X.toChartAtlas.IsChartCoordinates (X.exp v).schemeHom fun l => f l (W.symm v) := by
    obtain ⟨v, rfl⟩ := W.surjective v
    obtain ⟨x, rfl⟩ := hR ▸ R.surjective v
    obtain ⟨κ, hKappaNe6, q⟩ := value x
    exact (Torsion5.ProjectiveCoordCover.FieldInequalityAt.smul X.toProjectiveCoordCover7 (X.unitFactor2 x)).2 ⟨(Units.mk0 κ hKappaNe6)⁻¹, by rw [q]; exact (inv_smul_smul _ _).symm⟩
  obtain ⟨κ, -, q⟩ := value x
  rw [q, eval_smul_of_isHomogeneous hQ]
  refine mul_eq_zero_of_right _ (homogeneous_vanishing_of_dense_points (A := diagonalEqualizer.stepFiber.model5 A) (P := fun n : ℕ => (n • P :))
    (u := X.exp) (t := X.parameter) ⟨X.uniformization2.1, X.uniformization2.2, X.uniformization2.3, X.uniformization2.4⟩ σ (f := fun v l => f l (W.symm v))
    (differentiable_pi.2 fun l => (hf l).comp W.symm.differentiable) (fun v h => ?_) (fun τ v _ p b c => ?_) dense
    (z := fun n => W (remaining_condition X.Ω (n • a))) mor hQ (fun n => ?_) _)
  · obtain ⟨l, -, u, -⟩ := co v
    exact u.ne_zero (congrFun h l)
  · obtain ⟨u, hu⟩ := (Torsion5.ProjectiveCoordCover.FieldInequalityAt.smul X.toProjectiveCoordCover7 (co v)).1 (p ▸ Torsion5.ProjectiveCoordCover.FieldInequalityAt.map X.toProjectiveCoordCover7 (τ : ℂ →+* ℂ) (co v))
    rw [map_div₀]
    exact (congrArg₂ _ (congrFun hu c) (congrFun hu b)).trans (mul_div_mul_left _ _ u.ne_zero)
  · obtain ⟨κ, hKappaNe6, q⟩ := value (n • a)
    have := zero n
    rw [q, eval_smul_of_isHomogeneous hQ] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hKappaNe6)

end ThetaUniformization3

theorem ThetaUniformization3.exists_bounded_galois_realization (X : ThetaUniformization3 A σ g k N m) (N₀ : N ≠ 0) (hNormOne10 : 8 ∣ N) (hK : finrank ℚ K ≤ d)
    {P : CoordinateFamily A (RingHom.id K)} (dense : HasDenseMultiples P) {z : ℕ → Fin m → K}
    (hz : ∀ j, X.toChartAtlas.IsChartCoordinates (j • P).schemeHom (z j)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L) (Y : ThetaTraceModel K L g k N m),
      finrank ℚ L ≤ traceModelDegreeBound g k N d ∧ Y.Ω = X.Ω ∧ Y.form = X.form ∧ Y.z = z := by
  obtain ⟨e, rfl⟩ : ∃ e : AlgNumbers →+* ℂ, e.comp (algebraMap K AlgNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  have hN : Even N := even_iff_two_dvd.2 (.trans (by decide) hNormOne10)
  obtain ⟨R, hR⟩ := X.siegelProof.exists_differential_equiv_rat
  let j : V (Fin g) →+ diagonalEqualizer.stepFiber.KernelTestBounds (diagonalEqualizer.stepFiber.model5 A) e :=
    (X.exp.comp X.linear.mulVecLin.toAddMonoidHom).comp R.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = X.exp (X.linear *ᵥ remaining_condition X.Ω a) := by rw [← hR]; rfl
  have exponent (l) : j (k • localShiftPoint l) = 0 := by rw [hj, ← Nat.cast_smul_eq_nsmul ℝ]; exact X.exp_mul_integral_period_eq_zero l
  obtain ⟨L, _, _, le, deg, fix⟩ := exists_galois_field_theta_proportional (A := diagonalEqualizer.stepFiber.model5 A) (j := j) ⟨X.dim_eq, X.siegelProof, ⟨fun a z => by
    obtain ⟨l, q⟩ := X.kernel _ ((hj a).symm.trans z)
    exact ThetaArithmetic.T.mem_lattice_iff_eq_integral_shift.2 ⟨_, R.injective (by rw [hR, diagonalEqualizer.stepFiber.period_map_int_eq_fromCols_mulVec]; exact q.symm)⟩, k, X.ne_zero,
      fun l q => (ThetaArithmetic.T.mem_lattice_iff_eq_integral_shift.1 q).elim fun v q => q ▸ exponent v⟩, _, _, _, _,
    ⟨X.uniformization2.1, X.uniformization2.2, X.uniformization2.3, X.uniformization2.4⟩, X.det_ne_zero, hj⟩ X.ne_zero exponent N₀ hNormOne10
  let _ : Algebra K L := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  let i := e.comp (algebraMap L AlgNumbers)
  obtain ⟨a, ha⟩ := X.exists_period_preimage (CoordinateFamily.map A _ (RingHom.comp_id _) P)
  have mor (n : ℕ) : (X.exp (X.linear *ᵥ remaining_condition X.Ω (n • a))).schemeHom = specMap2 (e.comp (algebraMap K AlgNumbers)) ≫ (n • P).schemeHom := by
    rw [← hj, map_nsmul, hj]
    exact congrArg AbelianVarietyGalois.CoordinateFamily.schemeHom ((congrArg (n • ·) ha).trans (map_nsmul _ n P).symm)
  choose κ hKappaNe6 hκ using fun n => X.exists_unit_coords _ (hz n) (mor n)
  replace hκ (n) : (X.form · (n • a)) = κ n • i ∘ algebraMap K L ∘ z n := hκ n
  choose C hC using fun b => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (X.hSpan35 b)
  replace hC (x) : of C *ᵥ (X.form · x) = trivialAbelianVariety N X.Ω ((N : ℝ) • x) := funext fun b => by
    simpa [mulVec, dotProduct] using congrFun (hC b) x
  obtain ⟨M, f, hM⟩ := exists_matrix_descent_of_galois_eigen i (z := fun n => algebraMap K L ∘ z n) (C := of C) (o := 0)
    (fun h => trivialAbelianVariety_ne_zero X.siegelProof hN N₀ _ (by rw [← hC (0 • a), hκ, mulVec_smul, h, smul_zero])) fun τ hτ => by
      have hL (z) (m : z ∈ L) : τ.symm (e z) = e z := τ.symm_apply_eq.2 (hτ ⟨z, m⟩).symm
      have hσ (z) (m : z ∈ K) : τ.symm (e z) = e z := hL z (le m)
      obtain ⟨t, ht⟩ := IsWeightedAutomorphic.exists_scalar_proportional (ψ := fun b x => C b ⬝ᵥ (X.form · x))
        (ψ' := fun b x => (τ ∘ C b) ⬝ᵥ (X.form · x)) X.siegelProof (mul_ne_zero two_ne_zero X.ne_zero)
        (fun b => X.is_section_dot_product_forms _) (fun b => X.is_section_dot_product_forms _)
        (fun x => Function.ne_iff.1 ((hC x).trans_ne (trivialAbelianVariety_ne_zero X.siegelProof hN N₀ _))) fun x hx b c => by
          obtain ⟨y, hy⟩ := X.exists_period_preimage (diagonalEqualizer.stepFiber.conjugateMap (diagonalEqualizer.stepFiber.model5 A) hσ (j x))
          obtain ⟨t, ht⟩ := fix τ.symm hσ hL x y hx (hy.symm.trans (hj y).symm)
          obtain ⟨u, u₀, hu⟩ := X.exists_unit_coords (τ.symm : ℂ →+* ℂ) (X.unitFactor2 x) (x := y)
            ((congrArg AbelianVarietyGalois.CoordinateFamily.schemeHom hy).trans (by rw [hj]; rfl))
          rw [← hC, ← hC, hu] at ht
          have e (b) : C b ⬝ᵥ (X.form · x) = τ t * τ u * (τ ∘ C b) ⬝ᵥ (X.form · x) := by
            simpa [mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm] using congrArg τ (congrFun ht b)
          rw [e, e]
          ring
      refine ⟨t, fun n => smul_right_injective _ (hKappaNe6 n) ?_⟩
      simp only [smul_comm (κ n) t, ← mulVec_smul, ← hκ]
      rw [mulVec_smul]
      exact _root_.funext fun b => congrFun₂ ht b (n • a)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ⟨X.Ω, a, i, X.form, z, M, f, X.siegelProof,
    X.ne_zero, X.form_quasiperiodic, fun n => ⟨_, hKappaNe6 n, hκ n⟩, fun x b => ?_, fun Q n => X.eval_eq_zero_of_multiples dense mor⟩,
    deg.trans (Nat.factorial_le (by gcongr)), rfl, rfl, rfl⟩
  obtain ⟨Q, hQ, e⟩ := exists_homogeneous_dot_product (C b - f • i ∘ M b)
  have := X.eval_eq_zero_of_multiples dense mor hQ (fun n => by
    rw [e, hκ, dotProduct_smul, sub_dotProduct, smul_dotProduct]
    exact smul_eq_zero_of_right _ (sub_eq_zero.2 (congrFun (hM n) b))) x
  rw [e, sub_dotProduct, smul_dotProduct, sub_eq_zero] at this
  exact (congrFun (hC x) b).symm.trans this

end PeriodLatticeRealization
