/- Reading edition
Proves analyticity in charts, cancellation of nonzero holomorphic factors, preservation of
holomorphy by slash operators, cocycle identities, invariance criteria, and a polynomial
lower bound for automorphy factors.
-/

import P.PureShimura.A.ArithmeticAutomorphismsOfDomain
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra
import P.PureShimura.W.WronskianJacobianDeterminants

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity
open Matrix Filter Topology PureShimura2.EntrywiseAnalyticAt.P
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix ProjectiveThetaImageInvariance certificateBoxes blockMinGram)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
variable {D : Datum2} {u u' g : Vec2 D.n ℝ → ℂ} {k : ℕ} {y : Vec2 D.n ℝ} {γ δ : IntGL D.n}

theorem analyticOnNhd_comp_chart (c : ThetaCoordinateChange D) (h : D.IsHolomorphicAtIdentity u) : AnalyticOnNhd ℂ (fun v => u (c.pt v)) c.Ω := fun v hVMemOmega =>
  EntrywiseAnalyticAt.Y.analyticAt_comp_holomorphic h ((c.op.1.eventually_mem hVMemOmega).mono fun w m => (c.bij.1 w m).1)
    ((FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends c.B.mulVecLin v).congr ((c.op.1.eventually_mem hVMemOmega).mono fun w m => (FunctionalTranscendence.BoundedDomainChart.coord_pt_eq_mulVec c m).symm))
theorem eq_zero_of_eventually_zero_convex (c : ThetaCoordinateChange D) (h : D.IsHolomorphicAtIdentity u) (h' : D.IsHolomorphicAtIdentity u') (hg : D.IsHolomorphicAtIdentity g) (e : ∀ y ∈ D.X, u y * g y = u' y * g y)
    (n : ∃ y ∈ D.X, g y ≠ 0) : ∀ y ∈ D.X, u y = u' y := fun y hy => by
  obtain ⟨x, hx, n⟩ := n
  obtain ⟨m, p, -⟩ := c.bij.2 x hx
  have := (analyticOnNhd_comp_chart c h).eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_comp_chart c h') c.op.2.1.isPreconnected m
    ((((analyticOnNhd_comp_chart c hg _ m).continuousAt.eventually_ne (by rwa [p])).and (c.op.1.eventually_mem m)).mono fun w a =>
      mul_right_cancel₀ a.1 (e _ (c.bij.1 w a.2).1)) (c.bij.2 y hy).1
  simpa only [(c.bij.2 y hy).2.1] using this
variable (cn : ProjectiveThetaImageInvariance)
include cn
theorem holomorphic_certificateBoxes (c : ThetaCoordinateChange D) (a : IsAut2 D.L D.y₀ γ) (h : D.IsHolomorphicAtIdentity u) : D.IsHolomorphicAtIdentity (certificateBoxes D γ k u) :=
  holomorphic_div_pow (f := fun y => u (act2 γ y)) ((holomorphic_iff_chart c).2 ((((holomorphic_iff_chart c).1 h).comp (c.holomorphic γ a).differentiableOn fun v m =>
    (c.bij.2 _ (arithmeticAction_mem_of_terms a (c.bij.1 v m).1)).1).congr fun v m => congrArg u (c.bij.2 _ (arithmeticAction_mem_of_terms a (c.bij.1 v m).1)).2.1.symm))
      (matrixPointMap_mem_polyGrowth cn _).1 (fun _ hy => (finite_coord_valuations_below_one cn a hy).1) k
theorem action_compat_update (a : IsAut2 D.L D.y₀ γ) (hy : y ∈ D.X) : certificateBoxes D δ k u (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * certificateBoxes D (δ * γ) k u y := by
  rw [certificateBoxes, certificateBoxes, arithmeticAction_mul_apply, action_mul6, (finite_coord_valuations_below_one cn a hy).2.1, mul_pow, ← div_div, mul_div_cancel₀ _ (pow_ne_zero _ (finite_coord_valuations_below_one cn a hy).1)]
theorem compatible_weights_of_flow_estimates (a : IsAut2 D.L D.y₀ γ) (b : IsAut2 D.L D.y₀ δ) (l : ∀ y ∈ D.X, u (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * u y) (hy : y ∈ D.X) :
    certificateBoxes D (γ * δ) k u y = certificateBoxes D δ k u y := by
  rw [certificateBoxes, certificateBoxes, arithmeticAction_mul_apply, action_mul6, (finite_coord_valuations_below_one cn b hy).2.1, mul_pow, l _ (arithmeticAction_mem_of_terms b hy),
    mul_div_mul_left _ _ (pow_ne_zero _ (finite_coord_valuations_below_one cn a (arithmeticAction_mem_of_terms b hy)).1)]
theorem slash_eq_self_iff_invariant (a : IsAut2 D.L D.y₀ γ) (hy : y ∈ D.X) : certificateBoxes D γ k u y = u y ↔ u (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * u y := by
  rw [certificateBoxes, div_eq_iff (pow_ne_zero _ (finite_coord_valuations_below_one cn a hy).1), mul_comm]
theorem automorphy_factor_poly_lower_bound : ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ γ, IsAut2 D.L D.y₀ γ → ∀ y ∈ D.X, 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.idx5 (domainActionMatrix D γ) y‖ := by
  obtain ⟨C, c, h, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (h _ base_point_mem_domain).2.2.2.2
  refine ⟨C, c, C0, fun γ a y hy => ?_⟩
  obtain ⟨-, hFactorLeOne, -, hGrowthBound, -⟩ := h y hy
  have hGrowthNonneg : 0 ≤ C * (1 + ‖y‖) ^ c := by positivity
  have T1 := hGrowthBound.trans (mul_le_of_le_one_right hGrowthNonneg hFactorLeOne)
  rw [← (finite_coord_valuations_below_one cn a hy).2.2] at hGrowthBound
  have hGrowthSqBound := hGrowthBound.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (h _ (arithmeticAction_mem_of_terms a hy)).2.1) hGrowthNonneg)
  refine (one_le_sq_iff₀ (by positivity)).1 (hGrowthSqBound.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ T1 two_ne_zero) (sq_nonneg _)

end PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity
