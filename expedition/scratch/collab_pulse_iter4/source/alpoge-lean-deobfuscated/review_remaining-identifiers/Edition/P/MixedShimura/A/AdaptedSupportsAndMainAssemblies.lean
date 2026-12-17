/- Reading edition
Relates adaptedness of a coefficient vector to its nonvanishing support set containing
special linear patterns, and assembles two large implication chains from many supplied
structural hypotheses.
-/

import Mathlib
import P.MixedShimura.L.LieEnvelopeReductionAndGrowthLinearity
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem reduced_main_assembly : AtlasEnvelopeReduction := by
  intro n1 hPeriod hAnalyticComparison hComparisonAux hSmallInput hSmall hExistsPoint hFrame hFrameBound hJointInput germ atlas fin g
  classical
  obtain ⟨M₀, hAtlasBound, hGood15⟩ := atlas g
  refine ⟨M₀, hAtlasBound, fun M hM hd r T c₀ ⟨hSCondition, hs⟩ ⟨t1, hTCondition, hTProperty⟩ h0 => ?_⟩
  obtain ⟨L, -, -, 𝒞, -, hcov⟩ := hGood15 M hM hd r c₀
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (upperTriangularCoords (T t)) = T t := fun t ht => sym_unsym_of_transpose_eq (hs t ht).1
  set α : ℂ → Point3 (g + r) := fun t => upperTriangularCoords (T t) with hα
  have hSymAlphaMem : ∀ t ∈ ball (0 : ℂ) 1, sym (α t) ∈ siegelBlockMatrices g r := fun t ht => by rw [hsym t ht]; exact hs t ht
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (hSCondition p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨Y, -, hY⟩ := hcov (α 0) (hSymAlphaMem 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  let C : LocalChartModel Y.U (α 0) := { Y.C with mem := Y.full.all.1 ▸ hY }
  have hF : IsGaloisCompatible2 Y.U C := ⟨Y.full.all, Y.full.sign, Y.full.pairModel_property, Y.full.projective_chart_result_of_embedding⟩
  obtain ⟨s, t, ρ, a, hP, hind⟩ := hPeriod _ _ Y.U α C (han 0 hz) fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h hTCondition
    exact hTProperty (by rw [← hsym _ hTCondition, ← hsym _ hz]; exact congrArg sym this)
  obtain ⟨R⟩ := hAnalyticComparison _ _ s t Y.U _ C α ρ a hP
  obtain ⟨X⟩ := hComparisonAux _ _ s t Y.U _ C α ρ a hP R
  obtain ⟨hcan, hSmallProp, hSmallCond, hSmallAux, hRestrict⟩ := hSmall _ _ s t Y.U _ C α ρ a X
  have hAuxConstruction := hSmallInput _ _ s t Y.U _ C α ρ a hP X
  obtain ⟨uPt, hu2, hsum, huSpec, hmem⟩ := hExistsPoint _ _ X.c a X.Δ X.D X.arithmetic_action_preserves_curve hcan hSmallProp hSmallCond hSmallAux
  have hw0 : a uPt ∈ X.D := X.arithmetic_action_preserves_curve.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a uPt), w ∈ X.D := X.arithmetic_action_preserves_curve.isOpenDomain.mem_nhds hw0
  have hΔ : ∀ᶠ u in 𝓝 uPt, u ∈ X.Δ := X.arithmetic_action_preserves_curve.isOpen.mem_nhds hu2
  have hG : C.G = C.baseForm := funext fun v => by simp [LocalChartModel.G, hF.all.2]
  have hc : (fun w => 1 * X.hgZero2 w * (C.baseForm (X.s w))⁻¹) = X.c := funext fun w => by
    rw [Matrix.one_mul, ← hG]; rfl
  have hg0 : matrixAnalyticOn ℂ X.hgZero2 {a uPt} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.coeff_mem6 i j _ hw0
  have hEvalRightZero : ∀ i : t, ev (sym (α uPt)) (logDeriv2 X.c (.inr i) (a uPt)) = 0 := fun i => by
    have hz := (hAuxConstruction _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [hRestrict _ hw0 _ hz.2, ← (X.val uPt hu2).1]
    exact hFrame _ _ X.hgZero2 X.σ _ _ hg0 (X.hAnalyticLeft _ hw0) (hD.mono fun w hw => (hAuxConstruction w hw).2.1) (X.mem_props _ hw0).2.1 hz.1
  obtain ⟨E, hE, hESpec⟩ := hFrameBound _ s t (sym (α uPt)) (fun i => logDeriv2 X.c i (a uPt))
    (fun i => deriv (fun t => a t i) uPt) hEvalRightZero hsum (X.sigma_equivariant uPt hu2)
  have hdn : IsLocallyConstantAlongKernel X.c (a uPt) := by
    rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ hSpec
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
    have hTendsto := (X.arithmetic_action_preserves_curve.hAnalytic2 uPt hu2).continuousAt.tendsto
    have h1 : ∀ᶠ u in 𝓝 uPt, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
      filter_upwards [hΔ, hTendsto.eventually hSpec, hTendsto.eventually hψ.eventually_analyticAt] with u hu hk hImageUnit
      have hau := (X.arithmetic_action_preserves_curve.hAnalytic2 u hu).differentiableAt
      refine ⟨hImageUnit.differentiableAt.comp u hau, ?_⟩
      rw [fderiv_fun_comp u hImageUnit.differentiableAt hau]
      ext1
      refine hk (fderiv ℂ a u 1) ?_
      rw [← matrixFderiv_comp (fun i j => (hcan i j _ (X.arithmetic_action_preserves_curve.maps hu)).differentiableAt) hau,
        matrixDeriv_congr_eventually (Filter.mem_of_superset (X.arithmetic_action_preserves_curve.isOpen.mem_nhds hu) hSmallCond), matrixDeriv_const]
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 : ∀ᶠ u in 𝓝 uPt, ψ (a u) - ψ (a uPt) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
      sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
        (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
    have h4 := (n1 _).1 (ball (a uPt) ε) (fun w => ψ w - ψ (a uPt)) a uPt isOpen_ball (convex_ball _ _).isPreconnected
      (fun w hw => (hb w hw).1.sub analyticAt_const)
      ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a uPt)))),
        Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
          simpa [polyEvalAt, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
      (X.arithmetic_action_preserves_curve.ind uPt hu2) ((hTendsto.eventually (ball_mem_nhds _ hε)).and h3)
    exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)
  have hFin := fin g r _ _ Y.U _ C X.Q X.D (a uPt) X.s X.hgZero2 1 Y.mu hF
    ⟨⟨X.arithmetic_action_preserves_curve.isOpenDomain, X.arithmetic_action_preserves_curve.conv, hw0⟩, ⟨X.analytic3, X.coeff_mem6⟩, fun w hw => ⟨⟨(X.frameEquations w hw).1, C.sub (X.mem_props w hw).1, fun j => by
      have := (X.frameEquations w hw).2 j
      rw [← (hAuxConstruction w hw).1] at this
      exact this⟩, (X.mem_props w hw).2.1⟩, by rw [Matrix.one_mul, X.extensionCandidates uPt hu2, ← hG]; exact (X.val uPt hu2).2.2⟩
  simp only [hc] at hFin
  obtain ⟨S, Γ, 𝔩, 𝔫, -, hn, hNProp, hNAux⟩ := hFin hdn huSpec hmem
  rw [X.extensionCandidates uPt hu2] at hNAux
  have hB : ∀ u ∈ X.Δ, sym (α u) ∈ (fun p : ParameterFiberPair (g + r) (s ⊕ t) (hNLeMul3 (g + r) × hNLeMul3 (g + r)) => sym p.2.1) '' S :=
    fun u hu => ⟨_, hNProp _ (X.arithmetic_action_preserves_curve.maps hu), congrArg sym (X.extensionCandidates u hu)⟩
  obtain ⟨subSet, hsub, -⟩ := hn.left_combined_of_linear_input _ (hB uPt hu2)
  have g1 := (germ g r 𝔩 (sym (α uPt))).2 α (ball 0 ρ) (convex_ball _ _).isPreconnected hP.analytic
    (fun u hu => Y.mu.mem _ (C.sub (hP.mem hu))) uPt (X.sub hu2) (hΔ.mono fun u hu => hsub (hB u hu))
  have g2 := (germ g r 𝔩 (sym (α uPt))).2 α (ball 0 1) (convex_ball _ _).isPreconnected han hSymAlphaMem 0 hz
    (Filter.mem_of_superset (ball_mem_nhds _ hP.pos) g1)
  obtain ⟨hJointProp, hJointCond, hJointAux⟩ := (hJointInput g r 𝔩 _ subSet).2.1 _ (g2 0 hz)
  rw [hsym 0 hz] at hJointProp hJointCond hJointAux
  refine ⟨𝔩, hJointProp, fun u hu => by rw [hJointCond, ← hsym u hu]; exact g2 u hu, fun a' b ha hb => ?_⟩
  choose f hf using Y.cf
  have hPolyProp : isAlgIndependentGerm 0 fun u (i : s) => Sum.elim (α u) (fun p => F.embed2 (co M) c₀ (T u) (f p)) i.1 := fun P hP' => by
    refine hind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    have : (fun p => Y.U.x (α u) (C.f p)) = fun p => F.embed2 (co M) c₀ (T u) (f p) := funext fun p => by
      rw [show C.f p = Y.ι (f p) from hf p, (Y.rat _ (C.sub (hP.mem h2))).2, hsym u h3]
    rw [this]
    exact h1
  have h1 := card_le_of_transcendence_bound s _ hPolyProp (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _ ha (by
    rintro (p | p) hp
    · exact ⟨p.1, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_of_transcendence_bound s _ hPolyProp (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  have h5 := hNAux E hESpec
  rw [Fintype.card_coe] at hE
  omega

theorem exists_support_of_adapted {g r M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))} {x : PreservesUpper g r M → ℂ} (h : IsAdapted 𝒯 x) :
    ∃ 𝒰 : Finset (PreservesUpper g r M), CoversThetaIndices 𝒯 𝒰 ∧ ∀ k, k ∈ 𝒰 ↔ x k ≠ 0 := by
  classical
  obtain ⟨⟨T, hT, h1⟩, h2⟩ := h
  refine ⟨Finset.univ.filter fun k => x k ≠ 0, ⟨⟨T, hT, fun c hc => ?_⟩, fun o => (h2 o).imp fun c hc => ?_⟩,
    fun k => by simp⟩
  · simpa using Finset.prod_ne_zero_iff.1 h1 c hc
  · simpa using hc

theorem adapted_of_nonvanishing_product {g r M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))} {𝒰 : Finset (PreservesUpper g r M)} (h : CoversThetaIndices 𝒯 𝒰)
    {x : PreservesUpper g r M → ℂ} (hx : ∏ k ∈ 𝒰, x k ≠ 0) : IsAdapted 𝒯 x := by
  obtain ⟨⟨T, hT, h1⟩, h2⟩ := h
  rw [Finset.prod_ne_zero_iff] at hx
  exact ⟨⟨T, hT, Finset.prod_ne_zero_iff.2 fun c hc => hx _ (h1 c hc)⟩, fun o => (h2 o).imp fun c hc => hx _ hc⟩

theorem subvariety_monodromy_assembly : ReductionViaPrimeLocusLift := by
  intro good hCoreInput hAuxCondition cl hAuxInput hWeight hCoverRefinement root hExistsCover hConnectedCover least g
  obtain ⟨M₀, hAtlasBound, hGood15⟩ := good g
  refine ⟨M₀, hAtlasBound, fun M hM hd r W hW => ?_⟩
  obtain ⟨c, 𝒯, hG⟩ := hGood15 M hM hd
  have hB := hAuxCondition g r M c 𝒯 hG
  have hWs : ∀ T ∈ W, T ∈ siegelBlockMatrices g r := fun T h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨T1, hTMemW⟩ := hW.2.1
  obtain ⟨𝒰, hCover, h𝒰⟩ := exists_support_of_adapted (hB.off T1 (hWs _ hTMemW))
  obtain ⟨c₀, hc₀⟩ := hCover.2 none
  obtain ⟨U, ⟨hΓ, hUCondition, hx⟩, hU, -⟩ := (hCoverRefinement g r M c 𝒯 hG).2 𝒰 hCover _ hc₀
  obtain ⟨hhom, hprime⟩ := hWeight _ _ (siegelBlockMatrices g r) (co M) 𝒰 _ hc₀
  obtain ⟨𝔭, -, hpSpec⟩ := (hCoreInput g r).2.1
  obtain ⟨P, hP, hPProperty, hiff⟩ := hprime (fun x hx0 hrel => by
    have := (cl g r M c 𝒯 hG 𝔭 T1 (hpSpec T1 (hWs _ hTMemW)).1).2.2.2 x (adapted_of_nonvanishing_product hCover hx0)
    rw [(hpSpec T1 (hWs _ hTMemW)).2.1] at this
    exact this hrel) W hW ⟨T1, hTMemW, hWs _ hTMemW, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have hMemAndCoord : ∀ T ∈ nonvanishingLocus (siegelBlockMatrices g r) (co M) 𝒰, upperTriangularCoords T ∈ U.Ω ∧ U.x (upperTriangularCoords T) = ratioCoords2 (co M) (none, c₀) 𝒰 T := fun T h => by
    rw [hUCondition, hx, Set.mem_preimage]
    simp only [sym_unsym_of_transpose_eq h.1.1]
    exact ⟨h, trivial⟩
  obtain ⟨n, i, Q, S, Γ, hle, hcov, hconn, hS, hCoverSpec⟩ := hExistsCover _ _ U P hP fun z hz => by
    obtain ⟨T, hT, rfl⟩ := hPProperty hz
    exact ⟨_, (hMemAndCoord T hT).1, (hMemAndCoord T hT).2⟩
  have hMemOmega : ∀ p ∈ S, p.2.1 ∈ U.Ω := fun p hp => (hS p hp).1.2.1
  have hO : ∀ p ∈ S, sym p.2.1 ∈ nonvanishingLocus (siegelBlockMatrices g r) (co M) 𝒰 := fun p hp => by
    have := hMemOmega p hp
    rwa [hUCondition] at this
  have hxp : ∀ v, U.x v = ratioCoords2 (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  obtain ⟨𝔩, 𝔫, hn⟩ := hConnectedCover g r _ _ Q.h S Γ ⟨hcov, hconn, fun γ hγ => (hU.hFixes γ (hle hγ)).1,
    fun p hp => hU.mem _ (hMemOmega p hp), fun β hβ => hU.lift (root _ _ _ _ U Q S β (fun p hp => (hS p hp).1) hβ).1⟩
  obtain ⟨Φ, hΦ, hPhiSpec⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at hPhiSpec
  have hSymMemW : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp)).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => sym p.2.1) '' S, Φ, 𝔩, ?_, hΦ, ?_, fun T hT h0 => ?_,
    fun T hT => ⟨(hn.left_combined_of_linear_input T hT).1, (hn.left_combined_of_linear_input T hT).2.1, least g r _ Γ 𝔩 𝔫 hn T hT⟩, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hSymMemW p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, hSymMemW p hp, (hPhiSpec _ (hO p hp).1).2 ⟨hO p hp, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (hPhiSpec _ (hWs T hT)).1 h0
    obtain ⟨p, hp, hpx⟩ := hCoverSpec _ ((hiff _ h3).2 hT) h4
    obtain ⟨γ, hγ, hh⟩ := hU.sep _ (hMemOmega p hp) _ (hMemAndCoord T h3).1 (hpx.trans (hMemAndCoord T h3).2.symm)
    refine ⟨γ, hΓ ▸ hγ, _, ⟨p, hp, rfl⟩, ?_⟩
    rw [← ((hAuxInput _ _).2 γ (U.boundary_condition_of_approx γ hγ _ (hMemOmega p hp))).2.1, ← hh, sym_unsym_of_transpose_eq (hWs T hT).1]
  · obtain ⟨k, t, γ, h1, h2⟩ := hn.span A hA
    exact ⟨k, t, γ, fun j => ⟨hΓ ▸ hle (h1 j), (hn.exists_stabilize_of_monotone _ (h1 j)).2.1⟩, h2⟩

end MixedShimura2.AnalyticUniformization
