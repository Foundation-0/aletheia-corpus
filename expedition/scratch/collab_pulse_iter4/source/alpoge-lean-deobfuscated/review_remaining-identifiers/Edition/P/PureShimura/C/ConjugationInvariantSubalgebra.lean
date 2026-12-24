/- Reading edition
Establishes adjugate and scaled-inverse conjugation identities and entry expansions of
linear functionals, combining them to prove that a suitable subalgebra is invariant under
conjugation by the group.
-/

import P.PureShimura.A.AnalyticActionAlgebraicCoverFramework
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace PureShimura2.FunctionalTranscendence
open Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization

private lemma adjugate_conjugation_identity {n : Type} [Fintype n] [DecidableEq n] (X Y b : Matrix n n ℂ)
    (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    X * Y.adjugate * b * Y * X.adjugate - (X.det * Y.det) • b =
      (X.det * Y.det) • (X * Y⁻¹ * b * (Y * X⁻¹) - b) := by
  have hAdjX : X.adjugate = X.det • X⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hX, one_smul]
  have hAdjY : Y.adjugate = Y.det • Y⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hY, one_smul]
  rw [hAdjX, hAdjY, smul_sub]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

private lemma scaled_inverse_conjugation {n : Type} [Fintype n] [DecidableEq n] (k : ℂ) (hk : k ≠ 0)
    (P Q b : Matrix n n ℂ) (hPQ : P * Q = 1) :
    (k • P) * b * (k • P)⁻¹ = P * b * Q := by
  have hinv : (k • P)⁻¹ = k⁻¹ • Q := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hk, one_smul, hPQ])
  rw [hinv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [inv_mul_cancel₀ hk, one_smul]

private lemma linear_functional_entry_expansion {n : Type} [Fintype n] [DecidableEq n]
    (ℓ : Matrix n n ℂ →ₗ[ℂ] ℂ) (M : Matrix n n ℂ) :
    ℓ M = ∑ i, ∑ j, M i j * ℓ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

private lemma cast_rep_mul_inv {g : ActionDatum} (γ : SubFamily g) : repMatrix ℂ γ * repMatrix ℂ γ⁻¹ = 1 := by
  have h1 : g.ρ γ * g.ρ γ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  simp only [repMatrix]
  rw [show (Int.cast : ℤ → ℂ) = ⇑(Int.castRingHom ℂ) from rfl, ← Matrix.map_mul, h1,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem invariant_subalgebra_criterion_proof : CoverInertConjugateImplication := by
  unfold CoverInertConjugateImplication HeightSizeComparisons isInertConjugate
  intro hAnalyticLemma hImplicitLemma g m d _ _ U v1 C h S Γ 𝔥 s matrixMap basePoint hcov hpre hΓ hPosAt hs hgm h0 hEventually γ hγ V b hV hb
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  let ℓ : MatrixFamily g ℂ →ₗ[ℂ] ℂ := φ.comp V.mkQ
  have hℓ : ∀ x ∈ V, ℓ x = 0 := fun x hx => by
    simp [ℓ, (Submodule.Quotient.mk_eq_zero V).mpr hx]
  change ℓ (conjAction3 ℂ γ b - b) = 0
  let toMatrix2 : ParameterFiberPair g d (hNLeMul3 g × hNLeMul3 g) → MatrixFamily g ℂ := fun p => Matrix.of fun i j => p.2.2 (i, j)
  let toMatrixFn : ParameterFiberPair g d (hNLeMul3 g × hNLeMul3 g) → MatrixFamily g ℂ := fun p =>
    toMatrix2 p * (C.baseForm p.2.1).adjugate * b * C.baseForm p.2.1 * (toMatrix2 p).adjugate -
      ((toMatrix2 p).det * (C.baseForm p.2.1).det) • b
  let F : ParameterFiberPair g d (hNLeMul3 g × hNLeMul3 g) → ℂ := fun p => ℓ (toMatrixFn p)
  have hAnalytic : ∀ p ∈ S, AnalyticAt ℝ F p := by
    intro p hp
    refine AnalyticAt.restrictScalars (𝕜' := ℂ) ?_
    obtain ⟨hmul, -, hInv⟩ := hAnalyticLemma ℂ (ParameterFiberPair g d (hNLeMul3 g × hNLeMul3 g)) {p}
    have hE : matrixAnalyticOn ℂ toMatrix2 {p} := fun i j q _ => by
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : hNLeMul3 g × hNLeMul3 g => ℂ) (i, j)).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt q
    have hG : matrixAnalyticOn ℂ (fun q : ParameterFiberPair g d (hNLeMul3 g × hNLeMul3 g) => C.baseForm q.2.1) {p} := by
      intro i j q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      have hpr : AnalyticAt ℂ (fun r : ParameterFiberPair g d (hNLeMul3 g × hNLeMul3 g) => r.2.1) q :=
        ((ContinuousLinearMap.fst ℂ (Point3 g) (hNLeMul3 g × hNLeMul3 g → ℂ)).comp
          (ContinuousLinearMap.snd ℂ (d → ℂ) (StepFiber g (hNLeMul3 g × hNLeMul3 g)))).analyticAt q
      exact AnalyticAt.comp (x := q) (f := fun r : ParameterFiberPair g d (hNLeMul3 g × hNLeMul3 g) => r.2.1)
        (C.entryAnalytic i j q.2.1 (hPosAt q hp)) hpr
    have hbc : matrixAnalyticOn ℂ (fun _ : ParameterFiberPair g d (hNLeMul3 g × hNLeMul3 g) => b) {p} := fun i j q _ => analyticAt_const
    obtain ⟨hXAnalytic, hXDet, -⟩ := hInv _ toMatrix2 hE
    obtain ⟨hGAnalytic, hGDet, -⟩ := hInv _ _ hG
    have h4 := (hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmul _ _ _ _ _ hE hGDet).1 hbc).1
      hG).1 hXDet).1
    have hM : ∀ i j, AnalyticAt ℂ (fun q => toMatrixFn q i j) p := fun i j => by
      simp only [toMatrixFn, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (h4 i j p rfl).sub (((hXAnalytic p rfl).mul (hGAnalytic p rfl)).mul analyticAt_const)
    have hF : F = fun q => ∑ i, ∑ j, toMatrixFn q i j * ℓ (Matrix.single i j 1) :=
      funext fun q => linear_functional_entry_expansion ℓ (toMatrixFn q)
    rw [hF]
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (hM i j).mul analyticAt_const
  let σ : (d → ℂ) → StepFiber g (hNLeMul3 g × hNLeMul3 g) := fun w => (s w, fun e => matrixMap w e.1 e.2)
  have hσ : ContinuousAt σ basePoint :=
    hs.prodMk (continuousAt_pi.2 fun e => (hgm e.1 e.2 basePoint rfl).continuousAt)
  have hMatrixEq : ∀ w, toMatrix2 (w, σ w) = matrixMap w := fun w => by ext i j; rfl
  have hEventuallyZero : ∀ᶠ w in 𝓝 basePoint, (w, σ w) ∈ S ∧ F (w, σ w) = 0 := by
    filter_upwards [hEventually] with w ⟨hNonneg50, hNeZero55, hc⟩
    refine ⟨hNonneg50, ?_⟩
    obtain ⟨hμ, hY⟩ := C.ne (s w) hNeZero55
    have hC1 := hc.1
    have hX : (matrixMap w).det ≠ 0 := by
      rw [Matrix.det_mul] at hC1
      exact left_ne_zero_of_mul hC1
    have hUnitY : IsUnit (C.baseForm (s w)).det := isUnit_iff_ne_zero.mpr hY
    have hUnitX : IsUnit (matrixMap w).det := isUnit_iff_ne_zero.mpr hX
    have hGInv : (C.G (s w))⁻¹ = C.μ (s w) • (C.baseForm (s w))⁻¹ := Matrix.inv_eq_right_inv (by
      rw [LocalChartModel.G, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul,
        Matrix.mul_nonsing_inv _ hUnitY])
    have hconj : matrixMap w * (C.G (s w))⁻¹ * b * (matrixMap w * (C.G (s w))⁻¹)⁻¹ =
        matrixMap w * (C.baseForm (s w))⁻¹ * b * (C.baseForm (s w) * (matrixMap w)⁻¹) := by
      rw [hGInv, Matrix.mul_smul]
      refine scaled_inverse_conjugation _ hμ _ _ b ?_
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hUnitY, Matrix.mul_nonsing_inv _ hUnitX]
    have hmem := hc.2 V b hV hb
    dsimp only at hmem
    rw [hconj] at hmem
    simp only [F, toMatrixFn, hMatrixEq]
    rw [adjugate_conjugation_identity _ _ _ hX hY, map_smul, hℓ _ hmem, smul_zero]
  have hImplicit := hImplicitLemma g d (hNLeMul3 g × hNLeMul3 g) h S Γ hcov hpre F hAnalytic ⟨basePoint, σ, hσ, hEventuallyZero⟩
  obtain ⟨hp0, hFZero, hc0⟩ := hEventually.self_of_nhds
  have hGammaInv : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hq := hcov.exists_stabilize_of_monotone γ⁻¹ hGammaInv (basePoint, σ basePoint) hp0
  have hqMap := hImplicit _ hq
  obtain ⟨κ, hκ, hKappaSpec⟩ := C.stab γ⁻¹ (hΓ hGammaInv) (s basePoint) (hPosAt _ hp0)
  obtain ⟨hμ0, hA⟩ := C.ne (s basePoint) hFZero
  set A := C.baseForm (s basePoint) with hADef
  have hUnitA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hPi : repMatrix ℂ γ⁻¹ * repMatrix ℂ γ = 1 := by
    simpa using cast_rep_mul_inv γ⁻¹
  have hX : (matrixMap basePoint).det ≠ 0 := by
    have := hc0.1
    rw [Matrix.det_mul] at this
    exact left_ne_zero_of_mul this
  have hPiDetNe : (repMatrix ℂ γ⁻¹).det ≠ 0 := by
    intro hDetZero
    have := congrArg Matrix.det hPi
    rw [Matrix.det_mul, hDetZero, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hY : (κ • (repMatrix ℂ γ⁻¹ * A)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_mul]
    exact mul_ne_zero (pow_ne_zero _ hκ) (mul_ne_zero hPiDetNe hA)
  have hXe : matrixMap basePoint = (C.μ (s basePoint))⁻¹ • A := h0
  have hMatrixInv : (matrixMap basePoint)⁻¹ = C.μ (s basePoint) • A⁻¹ := Matrix.inv_eq_right_inv (by
    rw [hXe, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ0, one_smul,
      Matrix.mul_nonsing_inv _ hUnitA])
  have hScaledInv : (κ • (repMatrix ℂ γ⁻¹ * A))⁻¹ = κ⁻¹ • (A⁻¹ * repMatrix ℂ γ) := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκ, one_smul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hUnitA, hPi])
  have hXY : matrixMap basePoint * (κ • (repMatrix ℂ γ⁻¹ * A))⁻¹ = ((C.μ (s basePoint))⁻¹ * κ⁻¹) • repMatrix ℂ γ := by
    rw [hScaledInv, hXe, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv_cancel_left _ _ hUnitA]
  have hYX : κ • (repMatrix ℂ γ⁻¹ * A) * (matrixMap basePoint)⁻¹ = (κ * C.μ (s basePoint)) • repMatrix ℂ γ⁻¹ := by
    rw [hMatrixInv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv_cancel_right _ _ hUnitA]
  simp only [F, toMatrixFn, actFiber] at hqMap
  rw [show toMatrix2 (basePoint, act5 γ⁻¹ (σ basePoint).1, (σ basePoint).2) = matrixMap basePoint from by ext i j; rfl,
    show (σ basePoint).1 = s basePoint from rfl, hKappaSpec, adjugate_conjugation_identity _ _ _ hX hY, hXY, hYX, map_smul,
    smul_eq_mul] at hqMap
  have hconj : ((C.μ (s basePoint))⁻¹ * κ⁻¹) • repMatrix ℂ γ * b * ((κ * C.μ (s basePoint)) • repMatrix ℂ γ⁻¹) =
      conjAction3 ℂ γ b := by
    simp only [conjAction3, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show κ * C.μ (s basePoint) * ((C.μ (s basePoint))⁻¹ * κ⁻¹) = 1 by field_simp, one_smul]
  rw [hconj] at hqMap
  exact (mul_eq_zero.mp hqMap).resolve_left (mul_ne_zero hX hY)

end PureShimura2.FunctionalTranscendence
