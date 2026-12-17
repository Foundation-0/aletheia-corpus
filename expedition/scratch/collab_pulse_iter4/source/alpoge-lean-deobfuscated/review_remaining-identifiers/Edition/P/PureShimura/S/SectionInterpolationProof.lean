/- Reading edition
Combines domain realization, Galois lifts, Poincaré series properties and theta base
existence to prove interpolating sections that vanish outside the congruence orbit.
-/

import P.PureShimura.L.LocalAnalyticIdealNilpotence
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.C.CellAssignmentAndKernelStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.J
open Matrix Complex Filter Topology Metric HermitianTransfer.B PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.LinearGroup.Ab PureShimura2.heightSubmodule.P
open PureShimura2.W (directionalDeriv domainComplexDimension Int IsNondegenerate2 isIrreducibleDatum AdmissibleExtension boundedIntegralGeneratorData ExpansionTermIndex CoordinateRankEmbedding norm2 IsReduced2 approxClosure IsTrivialOn isLieEmbeddingWithBasepoint IsGenericPair reindexRat realSquareMatrix hasBoundedDenominator)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.LinearGroup.FunctionalRelations (aevalTower_aeval_scaled eval_mvPolynomial_mem)
open PureShimura2.N.ComplexStructureProjections (analyticAtSubalgebra)
open MvPolynomial (eval aeval IsHomogeneous)
section
variable {N m : ℕ} (l : Fin m → (Fin N → ℂ) → ℂ)
end
variable {D : Datum2} {M w : ℕ} {y : Vec2 D.n ℝ} (c : ThetaCoordinateChange D)
omit c in
theorem section_interpolation_holds (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (fr : Lie.AnalyticFrameCoordinates) (lv : F.CanonicalHeights2) (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (normExponent : FunctionalTranscendence.DefiningMatrixHeightBound)
    (guardedPhi : SideFactorFamily) (intCast_mulVec_eq : FinitelyGeneratedOfDegree2.FiniteMonomialChartCover) (hyPolar : AdaptedProfileScheme) (wz : LinearGroup.WronskianNonvanishing) (he : hadamardDivisionGrowth) (hDistLe6 : ThetaBaseExistence) (dg : growthFunctionVanishingOnZeros) (isFormula_set_eq : PoincareSeriesProperties) : SectionInterpolationVanishing := fun n => by
  obtain ⟨c₁, -, H⟩ := isFormula_set_eq n
  refine ⟨c₁ * (2 * ((n + 1) * (4 * n + 1)) + 1), fun D _ hn _ _ M w s p d hParam fs h k hk y hy g hgSpec => ?_⟩
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (s_ne_zero2 hDistLe6 p d h hy)
  obtain ⟨μ, hμ⟩ := coord_pow_mem_cross_ideal c hc ce normExponent hDistLe6 wz he p d hParam (fun i => (fs i).1.1) h hy n0
  obtain ⟨hOneLeIndex, hThreeLeTwoPowIndex, hOneLeCo, hKMulCoBound⟩ := shifted_domain_open_convex_bounded c hy
  obtain ⟨G, g1, g2, hGBound⟩ := dg _ _ ((4 * n + 1) * w) _ μ _ hOneLeIndex hThreeLeTwoPowIndex hOneLeCo hKMulCoBound (by positivity) (fun i => by
    have f : D.IsAutomorphicForm M w fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(relMatrix D).sub_mem ((relMatrix D).smul_mem (fs i).1 _)
      ((relMatrix D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := tagCoordMap ch idealUnit cn guardedPhi intCast_mulVec_eq hyPolar p d f
    exact growth_relation_of_poly_bound c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (one_le_one_add_norm3 x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := poly_bound_of_growth_relation c hy (FunctionalTranscendence.BoundedDomainChart.radius2 c hc ce fr) g1
  have mG : shiftedCoordEval y c G ∈ relMatrix D := ⟨holomorphic_pushforward c g1.1, C, _, hC⟩
  have hGDiff := (analyticAt_of_differentiableOn c normExponent hy g1.1).differentiableAt
  have hProdFDeriv := ((analyticAt_of_differentiableOn c normExponent hy (differentiableOn_pullback c hgSpec)).differentiableAt.fun_mul ((hGDiff.fun_pow 2).fun_inv (pow_ne_zero 2 g2))).hasFDerivAt
  generalize fderiv ℂ (fun z => ignoreExtra y c g z * (G z ^ 2)⁻¹) 0 = a at hProdFDeriv
  have dA : Differentiable ℂ fun z => ignoreExtra y c g 0 * (G 0 ^ 2)⁻¹ + a z := by fun_prop
  obtain ⟨C', hC'⟩ := hOneLeCo.isCompact_closure.exists_bound_of_continuousOn dA.continuous.continuousOn
  replace hC' := fun x m => hC' _ (subset_closure (mem_shifted_domain_and_eval c (x := x) (f := 0) m).1)
  have hMemD : shiftedCoordEval y c (fun z => ignoreExtra y c g 0 * (G 0 ^ 2)⁻¹ + a z) ∈ relMatrix D :=
    ⟨holomorphic_pushforward c dA.differentiableOn, C', 0, fun x m => (hC' x m).trans_eq (by simp)⟩
  have hA := fun z m => pullback_pushforward_eq c (y := y) (G := fun z => ignoreExtra y c g 0 * (G 0 ^ 2)⁻¹ + a z) (z := z) m
  change ∀ x ∈ D.X, ‖shiftedCoordEval y c (fun z => ignoreExtra y c g 0 * (G 0 ^ 2)⁻¹ + a z) x‖ ≤ C' at hC'
  generalize shiftedCoordEval y c (fun z => ignoreExtra y c g 0 * (G 0 ^ 2)⁻¹ + a z) = A at hMemD hA hC'
  have hPowMem := mul_mem (_root_.pow_mem mG 2) hMemD
  obtain ⟨f1, f2, hFSpec⟩ := H D hn M ((domainComplexDimension D + 1) * ((4 * n + 1) * w) * 2) k _ (C ^ 2 * C') p d hPowMem.1 (fun x m => by
    rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, pow_mul, mul_right_comm, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC x m) 2) (hC' x m) (norm_nonneg _) (sq_nonneg _)) (le_trans (by
      have : domainComplexDimension D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
      rw [mul_assoc c₁]
      exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_right ((4 * n + 1) * w) this])) hk)
  have z0 : ∀ x ∈ D.X, Siegel2.NonzeroScalarProportional (s x) (s y) → ∀ γ ∈ D.level2 M, act2 γ x ≠ y → shiftedCoordEval y c G (act2 γ x) = 0 := fun x m ⟨t, _, e⟩ γ i q => by
    have m' := arithmeticAction_mem_of_terms (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence i) m
    refine hGBound _ (mem_shifted_domain_and_eval c (f := 0) m').1 (fun z => q ?_) fun j => ?_
    · rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(mem_shifted_domain_and_eval c m').2, show s (act2 γ x) j = _ from (fs j).2 γ i x m, show s (act2 γ x) i₀ = _ from (fs i₀).2 γ i x m, e]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hNonIdentZero : ∀ γ : D.level2 M, γ ≠ 1 → shiftedCoordEval y c G (act2 γ y) = 0 := fun γ q =>
    z0 y hy ⟨1, one_ne_zero, (one_smul _ _).symm⟩ γ γ.2 fun e => q (linear_combination_not_torsion lv d hy γ e)
  have s1 : ∀ f, ∀ x ∈ D.X, EntrywiseAnalyticAt.certificateBoxes D 1 k f x = f x := fun f x m => by
    rw [EntrywiseAnalyticAt.certificateBoxes, arithmeticAction_one_apply, show domainActionMatrix D 1 = 1 from cast_integral_matrix_one, matrixPointMap_one cn m, one_pow, div_one]
  have hEvalZero : ∀ f, ignoreExtra y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (mem_shifted_domain_and_eval c hy).2
  refine ⟨_, f1, f2, ?_, fun v e => ?_, fun x m q => or_iff_not_imp_right.2 fun r => ?_⟩
  · refine ((tsum_eq_single 1 fun γ q => by simp [hNonIdentZero γ q]).trans (s1 _ y hy)).trans ?_
    rw [Pi.mul_apply, Pi.pow_apply, ← hEvalZero A, hA _ hKMulCoBound, shiftedCoordEval, sub_self, map_zero, add_zero, hEvalZero]
    field_simp
  · obtain ⟨u, rfl⟩ : ∃ u, c.B *ᵥ u = v := e ▸ FunctionalTranscendence.WronskianJacobian.span_bounded_elements_eq_top c hc ce v
    have hGammaAct := fun γ : D.level2 M => fun f m => ((automorphic_forms_closure_holds cn height_bound_of_offdiag lv D).2.2 γ k f (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence γ.2)).1 m
    have fd : ∀ f, D.IsHolomorphicAtIdentity f → directionalDeriv D (c.B *ᵥ u) f y = fderiv ℂ (ignoreExtra y c f) 0 u := fun f o => by rw [derivation_mulVec_eq_fderiv2 c o hy, finite_dim]
    have hFDeriv := fun f (o : D.IsHolomorphicAtIdentity f) => (analyticAt_of_differentiableOn c normExponent hy (differentiableOn_pullback c o)).differentiableAt.hasFDerivAt
    refine ((hFSpec y hy _ e).unique (hasSum_single 1 fun γ q => ?_)).trans ?_
    · rw [fd _ (hGammaAct γ _ hPowMem).1, (((hFDeriv _ (polyGrowth_comp_arithmeticAction c (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence γ.2) mG).1).pow 2).fun_mul (hFDeriv _ (hGammaAct γ _ hMemD).1)
        |>.congr_of_eventuallyEq (.of_forall fun z => mul_div_assoc _ _ _) : HasFDerivAt (ignoreExtra y c (EntrywiseAnalyticAt.certificateBoxes D γ k (shiftedCoordEval y c G ^ 2 * A))) _ 0).fderiv,
        hEvalZero, hNonIdentZero γ q]
      simp
    rw [fd _ (hGammaAct 1 _ hPowMem).1, fd _ hgSpec, ((hGDiff.hasFDerivAt.pow 2).fun_mul hProdFDeriv |>.congr_of_eventuallyEq
      ((hGDiff.continuousAt.eventually_ne g2).mono fun z q => by field_simp) : HasFDerivAt (ignoreExtra y c g) _ 0).fderiv,
      ((hGDiff.hasFDerivAt.pow 2).fun_mul (a.hasFDerivAt.const_add (ignoreExtra y c g 0 * (G 0 ^ 2)⁻¹)) |>.congr_of_eventuallyEq
        ((hOneLeIndex.eventually_mem hKMulCoBound).mono fun z m => (s1 _ _ (c.bij.1 _ m).1).trans (congrArg₂ (· ^ 2 * ·) (pullback_pushforward_eq c m) (hA z m))) :
          HasFDerivAt (ignoreExtra y c (EntrywiseAnalyticAt.certificateBoxes D (1 : D.level2 M) k (shiftedCoordEval y c G ^ 2 * A))) _ 0).fderiv, map_zero, add_zero]
  · refine (tsum_congr fun γ => ?_).trans tsum_zero
    simp [z0 x m q γ γ.2 fun e => r ⟨γ⁻¹, inv_mem γ.2, by rw [← e, ← arithmeticAction_mul_apply, inv_mul_cancel, arithmeticAction_one_apply]⟩]
end PureShimura2.SubdataAndModularForms.J
