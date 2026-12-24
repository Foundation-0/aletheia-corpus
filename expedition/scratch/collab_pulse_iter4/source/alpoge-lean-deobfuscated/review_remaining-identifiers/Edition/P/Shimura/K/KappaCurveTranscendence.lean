/- Reading edition
Combines analytic, atlas, Lie envelope, covering and product chart hypotheses to establish
the curve transcendence bound in the parametrized setting.
-/

import P.Shimura.M.MixedDomainCoordinateModelObligations
import P.Shimura.C.CurveTranscendenceBound
import P.MixedShimura.F.FiniteThetaChartCoversAndMainImplications

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura3.A
open Matrix Complex PureShimura2 PureShimura2.L Filter Topology Metric MixedDatum Module
open Siegel2 (SymplecticIndex CoordinateFamily)
open Siegel2.AnalyticUniformization (archimedeanSum sym upperTriangularCoords matrixAnalyticOn hNoPrimeFactor logDeriv2 GenericArcInDomain polyEvalAt isAlgIndependentGerm isLieSubalgebra matrixFderiv_comp matrixDeriv_congr_eventually matrixDeriv_const card_le_of_transcendence_bound)
open MixedShimura2.AnalyticUniformization (IsLocallyConstantAlongKernel)
variable {g r L M : ℕ} {B : MixedDatum g} {G : UniformizingFamily B r L M}
theorem _root_.MixedCoordinateModels.curve_transcendence_bound {level8 : ℕ} (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (j : Gate) (atlas : MixedShimura2.AnalyticUniformization.finiteThetaChartCover level8) (en : MixedShimura2.AnalyticUniformization.LieEnvelopeDimensionCondition) (l1 : SpecialSubvarietyAxioms) (exists_singleton_norm_lower_bound : AnalyticCountableUnionCriterion) (locUnif : ProjectionDimensionBound) (product_chart_input : LocalChartFamilyExists) : MixedCoordinateModels.CurveTranscendenceBound level8 := by
  classical
  intro g
  refine fun M ⟨hM, hd⟩ h3 r B κ _ θ 𝒯 hB z c₀ ⟨⟨hHolFst, m₁⟩, hHolSnd, m₂, t₁, ht₁, ne⟩ h0 => ?_
  obtain ⟨L, -, -, 𝒞, -, hAtlasProp⟩ := atlas g M ⟨hM, hd⟩ r c₀.1
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hSymLeftInv : ∀ t ∈ ball (0 : ℂ) 1, sym (upperTriangularCoords (z t).1) = (z t).1 := fun t ht => Siegel2.AnalyticUniformization.sym_unsym_of_transpose_eq (m₁ t ht).1
  obtain ⟨Y, -, hY⟩ := hAtlasProp (upperTriangularCoords (z 0).1) ((congrArg (· ∈ MixedShimura2.siegelBlockMatrices g r) (hSymLeftInv 0 hz)).mpr (m₁ 0 hz))
    ((hSymLeftInv 0 hz).symm ▸ left_ne_zero_of_mul (h0 0 hz))
  obtain ⟨G, U, v₁, C, e₁, -, -, -, hU, f₂, f₁, hG⟩ := product_chart_input g r L M M B _ Y κ θ 𝒯 c₀.2 hM h3 hB _ ⟨m₁ 0 hz, m₂ 0 hz⟩ hY
    (right_ne_zero_of_mul (h0 0 hz))
  have hChartInv := fun t ht => G.c.bij.2 _ (m₂ t ht)
  let α : ℂ → FunctionalTranscendence.Point3 G.interp := fun t => Sum.elim (upperTriangularCoords (z t).1) (G.c.cd (z t).2)
  have pa : ∀ t ∈ ball (0 : ℂ) 1, G.point2 (α t) = z t := fun t ht => Prod.ext (hSymLeftInv t ht) (hChartInv t ht).2.1
  obtain rfl : v₁ = α 0 := (Sum.elim_comp_inl_inr v₁).symm.trans (congrArg₂ Sum.elim
    ((Siegel2.AnalyticUniformization.unsym_sym _).symm.trans (congrArg (upperTriangularCoords ·.1) e₁))
    ((G.c.bij.1 _ (U.boundary_condition_of_approx 1 (one_mem _) _ (C.sub C.mem)).2).2.symm.trans (congrArg (G.c.cd ·.2) e₁)))
  obtain ⟨A, hA⟩ := G.c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 G.c.op.2.2.2.1)
  have lin : ∀ p, ∃ P : MvPolynomial _ ℂ, ∀ t ∈ ball (0 : ℂ) 1, α t p = MvPolynomial.eval (lexKey (z t)) P := by
    rintro (p | p)
    · exact ⟨.X (.inl p.1), fun t _ => (MvPolynomial.eval_X (f := lexKey (z t)) (Sum.inl p.1)).symm⟩
    · refine ⟨∑ i, .C (LinearMap.toMatrix' A p i) * .X (.inr i), fun t ht => (congrFun (LinearMap.congr_fun hA _) p).symm.trans ?_⟩
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, lexKey, Sum.elim_inr, ← (hChartInv t ht).2.2]
      exact congrFun (LinearMap.toMatrix'_mulVec A _).symm p
  have hHolZ : Siegel2.IsHolomorphicAtIdentity fun t => lexKey (z t) := fun p => p.rec hHolFst hHolSnd
  have hAnalyticOnBall := fun p => (hHolZ p).analyticOnNhd isOpen_ball
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht => analyticAt_pi_iff.2 fun p => (lin p).elim fun P e =>
    AnalyticOnNhd.congr isOpen_ball (fun t ht => AnalyticAt.aeval_mvPolynomial (hAnalyticOnBall · t ht) P) (fun t ht => (e t ht).symm) t ht
  obtain ⟨s, t, ρ, β, hP, ind⟩ := FunctionalTranscendence.normalized_evaluation_bound _ _ U α C (han 0 hz) fun h => ne ((pa _ ht₁).symm.trans ((congrArg G.point2
    (han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht₁)).trans e₁))
  have hBallSubRho : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have p0 := lt_min hP.pos one_pos
  obtain ⟨u, hu, l, n1, hTopFst, hTopSnd⟩ := top a x j en locUnif Y (ρ := min ρ 1) ⟨p0, hP.analytic.mono hBallSubRho, hP.mem.mono_left hBallSubRho, hP.analyticOnNhd_of_differentiableOn.mono hBallSubRho, fun Q h =>
    (FunctionalTranscendence.theta_height_parallelogram _).2 _ β (convex_ball _ _).isPreconnected hP.analyticOnNhd_of_differentiableOn hP.ind 0 (mem_ball_self hP.pos) Q
      (mem_of_superset (ball_mem_nhds 0 p0) h), hP.ne, fun p => (hP.coordAnalytic p).imp fun _ x => ⟨x.1, fun w h => x.2 w (hBallSubRho h)⟩,
    fun p => (hP.exists_poly_eval_ne_zero p).imp fun _ x => ⟨x.1, fun w h => x.2 w (hBallSubRho h)⟩,
    fun i j => (hP.analytic_entries i j).imp fun _ x => ⟨x.1, fun w h => x.2 w (hBallSubRho h)⟩⟩ (fun v h => ⟨(hU v h).1, (hU v h).2.1⟩) hG
  replace hu := ball_subset_ball (min_le_right _ _) hu
  let ev : (Unit → ℂ) →L[ℂ] ℂ := .proj ()
  obtain ⟨_, rfl, hPullbackProp⟩ := exists_singleton_norm_lower_bound g r B Unit (ev ⁻¹' ball 0 1) (fun w => z (ev w)) {pairedLocus l (G.point2 (α u))} (isOpen_ball.preimage ev.continuous)
    (((convex_ball _ _).linear_preimage (ev.restrictScalars ℝ).toLinearMap).isConnected ⟨0, hz⟩)
    (fun w hw => (AnalyticAt.pi (hAnalyticOnBall · _ hw)).comp (ev.analyticAt w)) (Set.image_subset_iff.2 fun w hw => ⟨m₁ _ hw, m₂ _ hw⟩)
    (Set.countable_singleton _) (fun _ e => ⟨l, _, n1, e⟩) ⟨fun _ => u, hu, ((ev.continuous.tendsto fun _ => u).eventually
      (hTopFst.and (isOpen_ball.mem_nhds hu))).mono fun t ht => ⟨_, rfl, pa _ ht.2 ▸ ht.1⟩⟩
  obtain ⟨hAtZeroFst, hAtZeroSnd, hAtZeroThird, -⟩ := (((l1 g r B).2 l _).2 n1).2.2.1 (z 0) (hPullbackProp ⟨0, hz, rfl⟩)
  refine ⟨l, hAtZeroFst, fun t ht => hAtZeroSnd.ge (hPullbackProp ⟨fun _ => t, ht, rfl⟩), fun a' b ha hb => ?_⟩
  have : ∀ p, ∃ k, ∀ v ∈ U.Ω, U.x v (C.f p) = Siegel2.F.embed2 (stateAt (MixedShimura2.co M) θ) c₀ (G.point2 v) k := by
    rintro (p | p)
    · obtain ⟨k, e⟩ := Y.cf p
      refine ⟨(k, c₀.2), fun v h => ?_⟩
      rw [f₁, e]
      exact (congrFun (hU v h).2.1 _).trans (((Y.rat _ (hU v h).1).2 k).trans (mul_div_mul_right _ _ (hU v h).2.2.1).symm)
    · obtain ⟨k, e⟩ := f₂ p
      refine ⟨(c₀.1, k), fun v h => ?_⟩
      rw [e]
      exact ((hU v h).2.2.2 k).trans (mul_div_mul_left _ _ (Y.rat _ (hU v h).1).1).symm
  choose f hf using this
  have hSumElimProp : isAlgIndependentGerm 0 fun u (i : s) => Sum.elim (α u) (fun p => Siegel2.F.embed2 (stateAt (MixedShimura2.co M) θ) c₀ (z u) (f p)) i.1 := fun P hP' => by
    refine ind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    simpa only [hf _ _ (C.sub (hP.mem h2)), pa u h3] using h1
  have h1 := card_le_of_transcendence_bound s _ hSumElimProp (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _
    ((a.G.f.hScaleSum _ _ a' _ α hHolZ (fun p t ht => (analyticAt_pi_iff.1 (han t ht) p).differentiableAt.differentiableWithinAt) ha).2
      fun p => (lin p).elim fun P e => ⟨Polynomial.X - Polynomial.C P, ⟨0, hz, ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩,
        fun t ht => by simp [e t ht]⟩) (by
    rintro (p | p) hp
    · exact ⟨p, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_of_transcendence_bound s _ hSumElimProp (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  rw [Fintype.card_coe] at hTopSnd
  omega
end MixedShimura3.A
end
