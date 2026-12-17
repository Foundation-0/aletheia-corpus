/- Reading edition
Shows coordinate maps are equivariant under homogeneous group elements fixing a base
point, and proves an analytic local surjectivity criterion used in a later assembly.
-/

import P.PureShimura.H.HeckeStabilizerDegreeBoundStatements
import P.PureShimura.S.SpecialPointsTorusStabilizers
import P.PureShimura.L.LocalChartAnalyticity
import P.PureShimura.G.GramFactorContinuityAndBounds
import P.PureShimura.T.ThetaCoordinateDominanceBounds
import P.PureShimura.A.AdjointEigenspacesAndAnalyticCharts
import P.PureShimura.A.AnalyticMatricesAndEigenprojections

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.SpecialPointTorsion
open Matrix Complex Filter Topology PureShimura2.L
variable {D : Datum2} {x y : Vec2 D.n ℝ} {g : SquareMatrix D.n ℝ}

theorem holoProj_mulVec_eq (h : harm D.L g) (y : Vec2 D.n ℝ) : D.pm (g *ᵥ y) * g.map ofReal = g.map ofReal * D.pm y := by
  refine N.ComplexStructureProjections.minusProj_intertwine ?_
  rw [N.ComplexStructureProjections.ad_ofReal_eq_map, N.ComplexStructureProjections.ad_ofReal_eq_map]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (h y).symm).trans (Matrix.map_mul (f := ofRealHom)))
theorem coordinate_equivariant_of_fixed (ch : N.BoundedFrobeniusPrime) (h : EntrywiseAnalyticAt.hasFamilySizeWithAdvice D g) (hx : x ∈ D.X) (e : g *ᵥ x = x) (hy : y ∈ D.X) :
    D.co x (g *ᵥ y) = g.map ofReal *ᵥ D.co x y := by
  have a := holoProj_mulVec_eq h.1.2 x
  have b := holoProj_mulVec_eq h.1.2 y
  have c := complexify_mulVec2 g x
  rw [e] at a c
  have d := (((ch D).1 x hx).2 y hy).2.2.1.isUnit
  have d' := (((ch D).1 x hx).2 _ (h.2 y hy)).2.2.1.isUnit
  have k : (D.pm (g *ᵥ y) * D.pm x + (1 - D.pm (g *ᵥ y)) * (1 - D.pm x)) * g.map ofReal =
      g.map ofReal * (D.pm y * D.pm x + (1 - D.pm y) * (1 - D.pm x)) := by
    linear_combination (norm := noncomm_ring) 2 * D.pm (g *ᵥ y) * a + 2 * b * D.pm x - a - b
  rw [Datum2.co, Datum2.co, mulVec_smul]
  conv_lhs => rw [c, mulVec_mulVec _ (D.pm _), b, ← mul_nonsing_inv_cancel_right _ (g.map ofReal) d, ← k]
  simp only [mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_left _ _ d']
theorem exists_finite_valuation_conditions {e : ℕ} {κ : Type} [Fintype κ] {F : (Fin e → ℂ) → κ → ℂ} (a : AnalyticAt ℂ F 0)
    (i : Function.Injective (fderiv ℂ F 0)) (L : (Fin e → ℂ) →L[ℂ] Fin e → ℂ) (l : ∀ w, L w = w → w = 0) :
    ∃ I : Fin e → κ, 𝓝 0 ≤ (𝓝 0).map fun w j => F w (I j) - F (L w) (I j) := by
  classical
  have d := a.hasStrictFDerivAt.sub (HasStrictFDerivAt.comp (g' := fderiv ℂ F 0) (f := L) 0
    (by rw [map_zero]; exact a.hasStrictFDerivAt) L.hasStrictFDerivAt)
  obtain ⟨I, h⟩ := MixedShimura2.AnalyticUniformization.exists_subfamily_separating (fun k => ((ContinuousLinearMap.proj k).comp
    (fderiv ℂ F 0 - (fderiv ℂ F 0).comp L) : (Fin e → ℂ) →L[ℂ] ℂ).toLinearMap) fun z t =>
      l z (i (sub_eq_zero.1 (funext t))).symm
  have := (hasStrictFDerivAt_pi.2 fun j => hasStrictFDerivAt_pi'.1 d (I j)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2
    (LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 fun z t => h z (congrFun t))))
  simp only [Pi.sub_apply, Function.comp_apply, map_zero, sub_self] at this
  exact ⟨I, this.ge⟩

theorem levelSubgroupEtaleReduction_holds (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (hbMem : N.AdaptedValuationEstimates) (overflow_le_bucket_capacity : F.SpecialLieStructure) (c2 : scaleFactor5.LocalChartsExist) (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) : LevelSubgroupEtaleReduction := by
  intro D M κ _ θ 𝒯 _ _ B V x δ i₀ o iso fx mp hd n
  have hx := o.1
  have hIsoCondition := scaleFactor5.SpecialPointStructure.basisChange_iff_entrywise.1 iso
  obtain ⟨K⟩ := c2 D
  obtain ⟨J⟩ := c2 (EntrywiseAnalyticAt.P.channelSide hx)
  obtain ⟨-, -, -, -, -, hChartCondition, hChartRelation, -⟩ := overflow_le_bucket_capacity D V x o
  have hPointMemAndCoord : ∀ v ∈ J.Ω, J.pt v ∈ D.X ∧ D.co x (J.pt v) = J.B *ᵥ v := fun v m => ⟨EntrywiseAnalyticAt.P.rebased_domain_eq hx ▸ (J.bij.1 v m).1, J.toThetaCoordinateChange.co m⟩
  have hCoordMemAndPoint : ∀ y ∈ D.X, J.A *ᵥ D.co x y ∈ J.Ω ∧ J.pt (J.A *ᵥ D.co x y) = y := fun y m => by
    obtain ⟨a, b, c⟩ := J.bij.2 y ((EntrywiseAnalyticAt.P.rebased_domain_eq hx).symm ▸ m)
    rw [show D.co x y = _ from c.symm, mulVec_mulVec, J.exists_fourth_roots.1, one_mulVec]
    exact ⟨a, b⟩
  obtain ⟨hBaseCoordCondition, hBaseCoordRelation⟩ := hCoordMemAndPoint x hx
  rw [show D.co x x = 0 by rw [Datum2.co, show D.pm x *ᵥ permutationTags x = 0 from N.ComplexStructureProjections.minusProj_mulVec_of_mulVec_zero (ad_mulVec_self _), mulVec_zero, smul_zero],
    mulVec_zero] at hBaseCoordCondition hBaseCoordRelation
  have sl : ∀ ξ ∈ D.slice V x, D.pm x *ᵥ ξ = ξ := by
    rintro _ ⟨-, ξ, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, lowerProj_idempotent (mem_periods_of_mem_domain hx)]
  have hLinearMapMulVec : ∀ (α : SquareMatrix D.n ℚ) (φ : ℂ →ₗ[ℚ] ℚ) ξ, φ ∘ ((realMatrix α).map ofReal *ᵥ ξ) = α *ᵥ (φ ∘ ξ) := fun α φ ξ =>
    funext fun i => by simp [realMatrix, mulVec, dotProduct, ← Rat.smul_def]
  have st : ∀ ξ ∈ D.slice V x, ((realMatrix δ).map ofReal).mulVecLin ξ ∈ D.slice V x := fun ξ m =>
    ⟨mem_rationalSpan_iff_forall_functional.2 fun φ => (hLinearMapMulVec δ φ ξ).symm ▸ mp.le ⟨_, mem_rationalSpan_iff_forall_functional.1 m.1 φ, rfl⟩, ((realMatrix δ).map ofReal).mulVecLin ξ, by
      have := holoProj_mulVec_eq hIsoCondition.1.2 x
      rw [show realMatrix δ *ᵥ x = x from fx] at this
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, this, ← mulVec_mulVec, sl ξ m]⟩
  let b := (Module.finBasisOfFinrankEq ℂ _ hChartRelation).equivFun
  obtain ⟨T, hT⟩ : ∃ T : (Fin (D.hFinMod V x) → ℂ) →L[ℂ] Vec2 D.n ℂ, ∀ w, T w = b.symm w :=
    ⟨LinearMap.toContinuousLinearMap ((D.slice V x).subtype ∘ₗ b.symm.toLinearMap), fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : (Fin (D.hFinMod V x) → ℂ) →L[ℂ] Fin (D.hFinMod V x) → ℂ, ∀ w, T (L w) = (realMatrix δ).map ofReal *ᵥ T w :=
    ⟨LinearMap.toContinuousLinearMap (b.toLinearMap ∘ₗ LinearMap.restrict _ st ∘ₗ b.symm.toLinearMap), fun w => by
      rw [hT, hT]; exact congrArg Subtype.val (b.symm_apply_apply _)⟩
  have t1 : ∀ w, T w ∈ D.slice V x := fun w => hT w ▸ (b.symm w).2
  have t2 : Function.Injective T := fun w w' e => b.symm.injective (Subtype.ext (by rwa [hT, hT] at e))
  let A := (LinearMap.toContinuousLinearMap J.A.mulVecLin).comp T
  have a0 : ∀ᶠ w in 𝓝 0, J.pt (A w) ∈ D.X ∧ D.co x (J.pt (A w)) = T w := (A.continuous.continuousAt.eventually
    (J.op.1.mem_nhds ((map_zero A).symm ▸ hBaseCoordCondition))).mono fun w m => (hPointMemAndCoord _ m).imp_right fun e => e.trans
      ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ T w) J.exists_fourth_roots.2).trans (sl _ (t1 w))))
  obtain ⟨hCdMem, hPointCdEq, hCdCondition⟩ := K.bij.2 x hx
  obtain ⟨τ, a1, a2, a3⟩ : ∃ τ : (Fin (D.hFinMod V x) → ℂ) → Fin K.N → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = K.cd x ∧
      ∀ᶠ w in 𝓝 0, K.pt (τ w) = J.pt (A w) := by
    have e : ∀ y ∈ D.X, K.A *ᵥ D.co D.y₀ y = K.cd y := fun y m => by
      rw [← (K.bij.2 y m).2.2, mulVec_mulVec, K.exists_fourth_roots.1, one_mulVec]
    exact ⟨fun w => K.A *ᵥ D.co D.y₀ (J.pt (A w)), ((LinearMap.toContinuousLinearMap K.A.mulVecLin).analyticAt _).comp
      ((AdjointCharts.analyticAt_coord_comp_chart ch idealUnit hbMem J.toThetaCoordinateChange ((EntrywiseAnalyticAt.P.rebased_domain_eq hx).symm ▸ EntrywiseAnalyticAt.P.base_point_mem_domain) hBaseCoordCondition).comp_of_eq (A.analyticAt 0) (map_zero A)),
      by simp only [map_zero, hBaseCoordRelation, e x hx], a0.mono fun w m => by simp only [e _ m.1, (K.bij.2 _ m.1).2.1]⟩
  have cp : ∀ {ι : Type} [Fintype ι] (R : (Fin K.N → ℂ) → ι → ℂ), AnalyticAt ℂ R (K.cd x) →
      fderiv ℂ (R ∘ τ) 0 = (fderiv ℂ R (K.cd x)).comp (fderiv ℂ τ 0) := fun R a =>
    a2 ▸ fderiv_comp 0 (a2.symm ▸ a.differentiableAt) a1.differentiableAt
  have hDerivTauInjective : Function.Injective (fderiv ℂ τ 0) := fun u v e => t2 (by
    rw [← T.fderiv (x := 0), ← EventuallyEq.fderiv_eq (f₁ := (fun v => D.co x (K.pt v)) ∘ τ) ((a0.and a3).mono fun w m =>
      (congrArg _ m.2).trans m.1.2), cp _ (AdjointCharts.analyticAt_coord_comp_chart ch idealUnit hbMem K.toThetaCoordinateChange hx hCdMem)]
    exact congrArg (fderiv ℂ _ (K.cd x)) e)
  obtain ⟨-, -, -, -, holomorphic⟩ := hFinMod D K.toThetaCoordinateChange
  have hAnalytic2 := fun k => (holomorphic _).1 (B.holomorphic k).1
  have ar : ∀ k, AnalyticAt ℂ (fun v => Siegel2.F.embed2 θ i₀ (K.pt v) k) (K.cd x) := fun k =>
    (hAnalytic2 k _ hCdMem).div (hAnalytic2 i₀ _ hCdMem) (hPointCdEq.symm ▸ n)
  obtain ⟨f, hChartSpec⟩ := FunctionalTranscendence.chart2 B hAnalytic2 hCdMem (hPointCdEq.symm ▸ n)
  have hChartAnalytic := analyticAt_pi_iff.2 fun p => ar (f p)
  obtain ⟨I, h⟩ := exists_finite_valuation_conditions (hChartAnalytic.comp_of_eq a1 a2) (by rw [cp _ hChartAnalytic]; exact hChartSpec.comp hDerivTauInjective) L fun w e => t2 (by
    have s : T w ∈ degreeBlock (V ⊓ LinearMap.ker (δ - 1).mulVecLin) := mem_rationalSpan_iff_forall_functional.2 fun φ => ⟨mem_rationalSpan_iff_forall_functional.1 (t1 w).1 φ, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, ← hLinearMapMulVec, ← hL, e, one_mulVec, sub_self]⟩
    rw [map_zero, ← sl _ (t1 w)]
    refine N.ComplexStructureProjections.minusProj_mulVec_of_mulVec_zero ((Submodule.span_le (p := LinearMap.ker (D.complexAdjoint x).mulVecLin)).2 (Set.image_subset_iff.2 fun a m => ?_) s)
    exact (complexAdjoint_complexify x _).trans ((congrArg permutationTags (hd a m.1 (sub_eq_zero.1 (by
      simpa only [mulVecLin_apply, sub_mulVec, one_mulVec] using LinearMap.mem_ker.1 m.2)))).trans (funext fun _ => rfl)))
  have hPointTendstoWithin : Tendsto (fun w => J.pt (A w)) (𝓝 0) (𝓝[D.subspaceSlice V x] x) := tendsto_nhdsWithin_iff.2 ⟨by
    simpa only [map_zero, hBaseCoordRelation, Function.comp_def] using (((J.hAnalytic2.1 _ hBaseCoordCondition).continuousAt.comp_of_eq A.continuous.continuousAt
      (map_zero A))).tendsto, a0.mono fun w m => (hChartCondition _ m.1).2 (m.2.symm ▸ t1 w)⟩
  refine ⟨f ∘ I, h.trans ((map_congr ?_).trans_le (map_mono hPointTendstoWithin))⟩
  filter_upwards [a0, a3, (L.continuous.tendsto' 0 0 (map_zero L)).eventually a3] with w m e e'
  have := (hCoordMemAndPoint _ (hIsoCondition.2 _ m.1)).2
  rw [coordinate_equivariant_of_fixed ch hIsoCondition hx fx m.1, m.2, ← hL] at this
  simp only [Function.comp_def, e, e'.trans this]
  rfl

end PureShimura2.GeometricPointStabilizers.SpecialPointTorsion
