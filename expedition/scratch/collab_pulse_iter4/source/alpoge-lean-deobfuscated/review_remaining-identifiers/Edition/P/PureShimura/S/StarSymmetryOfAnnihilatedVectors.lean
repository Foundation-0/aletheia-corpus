/- Reading edition
Shows complex conjugation commutes with the adjoint-type operators and preserves
annihilated vectors, then uses positivity of a complexified Killing form to force
isotropic annihilated vectors to vanish.
-/

import P.PureShimura.C.CommutingFrameDerivationsAndSpecialization
import P.PureShimura.L.LocalChartAnalyticity
import P.PureShimura.C.ComplexifiedProjectionProperties

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2.P
open Matrix Finset Complex Filter Topology PureShimura2.L
open scaleFactor5 (LocalAlgebraicChart isChartAnalyticAt)
open scaleFactor5.Ab (chart_analytic_iff_analyticAt_pt eventually_nhdsWithin_iff_chart)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (holoProj_mulVec_eq antiholoProj_mulVec_eq mem_periodPoints_of_mem_domain)
open scoped ComplexOrder
variable {D : Datum2} {y : Vec2 D.n ℝ} {x : Vec2 D.n ℂ}

theorem star_ad_mulVec4 (Z a : Vec2 D.n ℂ) : star (ad D.L ℂ Z *ᵥ a) = ad D.L ℂ (star Z) *ᵥ star a :=
  (comp_mulVec4 (starRingEnd ℂ) _ a).trans (congrArg (· *ᵥ _) (ad_map_ringHom _ Z))
theorem star_complexAdjoint_mulVec (y : Vec2 D.n ℝ) (a : Vec2 D.n ℂ) : star (D.complexAdjoint y *ᵥ a) = D.complexAdjoint y *ᵥ star a := by rw [Datum2.complexAdjoint, star_ad_mulVec4, EntrywiseAnalyticAt.P.star_complexify]
theorem star_conj_operator_mulVec (y : Vec2 D.n ℝ) (a : Vec2 D.n ℂ) : star (D.bracket2 y *ᵥ a) = D.pm y *ᵥ star a := by
  simp only [antiholoProj_mulVec_eq, holoProj_mulVec_eq, star_neg, star_smul, star_add, star_complexAdjoint_mulVec, star_inv₀, star_ofNat, RCLike.star_def, conj_I, map_inv₀, map_ofNat]
  module
theorem star_e2_mulVec (Z a : Vec2 D.n ℂ) : star (D.e2 Z *ᵥ a) = D.e2 (star Z) *ᵥ star a := by
  simp only [Datum2.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, star_add, star_smul, star_ad_mulVec4, star_inv₀, star_ofNat]
theorem annihilated_star (h : stripRegion D x) : stripRegion D (star x) := fun y hy => by rw [← star_complexAdjoint_mulVec, h y hy, star_zero]
theorem eq_zero_of_annihilated_isotropic (h : stripRegion D x) (e : star x ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ x = 0) : x = 0 := by_contra fun z => by
  have := (pos_coeff D.mem.2).dotProduct_mulVec_pos z
  have q : ofRealHom.mapMatrix (D.twistedKillingForm D.y₀) = -(killingMatrix2 D.L ℂ * (1 + (D.complexAdjoint D.y₀ ^ 2 + D.complexAdjoint D.y₀ ^ 2))) := by
    rw [Datum2.twistedKillingForm, two_smul, Datum2.complexAdjoint, ad_complexify, killing_complexify]
    simp only [map_neg, map_mul, map_add, map_one, map_pow]; rfl
  replace this := this.trans_eq (congrArg (star x ⬝ᵥ · *ᵥ x) q)
  simp [neg_mulVec, ← mulVec_mulVec, add_mulVec, sq, h _ EntrywiseAnalyticAt.P.base_point_mem_domain, e] at this

theorem height_bound_of_growth_and_placement : SpanCongruenceBound := fun D x h => by
  obtain ⟨e, hESpec⟩ := scaleFactor5.SpanProjection.ex D
  have k : ∀ x, (∀ y ∈ D.X, D.pm y *ᵥ x = 0) → stripRegion D x := fun x h y hy => by
    have := scaleFactor5.SpanProjection.defectIdeal hESpec EntrywiseAnalyticAt.P.base_point_mem_domain (neg_ne_zero.2 I_ne_zero) scaleFactor5.SpanProjection.ad_mulVec_mem_localEigenSpace (fun w m => m.self_of_nhdsWithin EntrywiseAnalyticAt.P.base_point_mem_domain) x
      (eventually_mem_nhdsWithin.mono fun z m => by
        have := h z m
        rw [holoProj_mulVec_eq, smul_eq_zero_iff_right (by simp), sub_eq_zero] at this
        exact (congrArg (· + _) (neg_smul I _)).trans (neg_add_eq_zero.2 this))
    rw [Datum2.complexAdjoint, ← scaleFactor5.SpanProjection.projection_complex_fixes_point hESpec hy, ← ((scaleFactor5.SpanProjection.flip_conjugate_holds D e hESpec).2.1 _).2, ← mulVec_mulVec, this, mulVec_zero]
  exact h.elim (k x) fun h => star_star x ▸ annihilated_star (k _ fun y hy => by rw [← star_conj_operator_mulVec, h y hy, star_zero])

theorem continuousWithinAt_of (c : FunctionalTranscendence.ThetaCoordinateChange D) (h : y ∈ D.X) {f : scaleFactor5.ComplexFunction2 D} (a : isChartAnalyticAt D f y) : ContinuousWithinAt f D.X y :=
  (((chart_analytic_iff_analyticAt_pt c h).1 a).continuousAt.comp_continuousWithinAt (c.hAnalytic2.2 y h)).congr
    (fun x e => congrArg f (c.bij.2 x e).2.1.symm) (congrArg f (c.bij.2 y h).2.1.symm)
theorem of_local_separation (frameworkInput : F.SpecialPointCountabilityAndDensity) {f : scaleFactor5.ComplexFunction2 D} (h : ∀ᶠ x in 𝓝[D.X] y, ContinuousWithinAt f D.X x ∧ (D.IsSpecialPoint x → f x = 0)) :
    ∀ᶠ x in 𝓝[D.X] y, f x = 0 := ((eventually_eventually_nhdsWithin.2 h).and self_mem_nhdsWithin).mono fun x ⟨e, m⟩ => by
  have := mem_closure_iff_nhdsWithin_neBot.1 ((frameworkInput D).2.2 ⊤ x ⟨m, fun _ _ _ _ => trivial, mem_realSpan_top⟩)
  have s : {x' ∈ D.subspaceSlice ⊤ x | D.IsSpecialPoint x'} ⊆ D.X := fun _ p => p.1.1
  exact tendsto_nhds_unique_of_eventuallyEq ((e.self_of_nhdsWithin m).1.mono s) tendsto_const_nhds
    (((e.filter_mono (nhdsWithin_mono _ s)).and self_mem_nhdsWithin).mono fun z p => p.1.2 p.2.2)

theorem frame_projection_entries (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (frameworkInput : F.SpecialPointCountabilityAndDensity) (hSolve2 : polynomialClosureProperties) : rowVanishingFromSpecialPoints := fun D K μ r k y hy o h => by
  have e1 : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧ ∀ k, r k ∈ μ.O x :=
    .and self_mem_nhdsWithin (eventually_all.2 fun k => ((μ.hom y hy).2.2.2 _ (o k)).2.2.1)
  have cp : Continuous D.pm := (((EntrywiseAnalyticAt.P.continuous_ad3.comp EntrywiseAnalyticAt.P.complexify_eq_linear).const_smul I).sub ((EntrywiseAnalyticAt.P.continuous_ad3.comp EntrywiseAnalyticAt.P.complexify_eq_linear).pow 2)).const_smul (2 : ℂ)⁻¹
  have e2 := eventually_all.2 fun j => of_local_separation frameworkInput (f := fun x => ((μ.val x ∘ r) ᵥ* D.pm x) j) ((e1.and h).mono fun x p =>
    ⟨tendsto_finset_sum univ fun k _ => (continuousWithinAt_of K.toThetaCoordinateChange p.1.1 ((μ.hom x p.1.1).2.2.2 _ (p.1.2 k)).2.2.2.1).mul
      (cp.matrix_elem k j).continuousWithinAt, fun m => congrFun (p.2 m) j⟩)
  refine funext fun j => ((μ.hom y hy).2.2.2 _ (o j)).2.2.2.2.1 ((e1.and (eventually_eventually_nhdsWithin.2 e2)).mono
    fun x ⟨⟨m, o⟩, e⟩ => congrFun (?_ : μ.val x ∘ r = 0) j)
  have q : ∀ z, ∀ x' ∈ D.X, D.e2 (K.B.map star *ᵥ star (K.cd x')) *ᵥ star z = star (EntrywiseAnalyticAt.P.E D x' *ᵥ z) := fun z x' p => by
    rw [star_e2_mulVec, ← (K.bij.2 x' p).2.2]
    exact congrArg (D.e2 · *ᵥ _) (comp_mulVec4 (starRingEnd ℂ) _ _).symm
  have z := fun z => hSolve2 _ _ (fun v => μ.val (K.pt v) ∘ r) (fun u => D.e2 (K.B.map star *ᵥ u) *ᵥ star (D.bracket2 D.y₀ *ᵥ z)) (K.cd x)
    (AnalyticAt.pi fun k => (chart_analytic_iff_analyticAt_pt K.toThetaCoordinateChange m).1 ((μ.hom x m).2.2.2 _ (o k)).2.2.2.1)
    (fun u => have a : FunctionalTranscendence.MatrixAnalyticity.AnalyticMatrixAt ℂ (fun u => ad D.L ℂ (K.B.map star *ᵥ u)) u := .ad D.L (FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends (K.B.map star).mulVecLin u)
      ((((FunctionalTranscendence.MatrixAnalyticity.AnalyticMatrixAt.const 1).add a).add (a.exists_lattice_matrix_factorization.smul (2 : ℂ)⁻¹)).modularAction analyticAt_const).differentiableAt)
    ((((eventually_nhdsWithin_iff_chart K.toThetaCoordinateChange m).1 e).and (K.op.1.eventually_mem (K.bij.2 x m).1)).mono fun v p => by
      have := q (D.bracket2 D.y₀ *ᵥ z) _ (K.bij.1 v p.2).1
      rw [(K.bij.1 v p.2).2] at this
      beta_reduce
      rw [this, mulVec_mulVec, ← (EntrywiseAnalyticAt.P.chart_single_step_contraction ch idealUnit (K.bij.1 v p.2).1).a, ← mulVec_mulVec, star_conj_operator_mulVec, dotProduct_mulVec,
        funext p.1]
      exact zero_dotProduct _)
  simp only [(K.bij.2 x m).2.1] at z
  have k' : ∀ W, stripRegion D W → (μ.val x ∘ r) ⬝ᵥ W = 0 := fun W p => (consistentBlockSum.sum2 m (fun i => consistentBlockSum.mul m ⟨o i, rfl⟩ (consistentBlockSum.const m (W i)))
    univ).2.symm.trans ((congrArg _ (k W p)).trans (consistentBlockSum.topPath m).2)
  obtain ⟨W, hW⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (EntrywiseAnalyticAt.P.isUnit_killingMatrix_det (D := D))) (μ.val x ∘ r)
  simp only [← hW, ← dotProduct_mulVec] at z k' ⊢
  have w : stripRegion D W := height_bound_of_growth_and_placement D W (.inr fun x' p => eq_zero_of_vecMul_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero _ fun u => by
    have i := EntrywiseAnalyticAt.P.chart_single_step_contraction ch idealUnit p
    have := z ((EntrywiseAnalyticAt.P.E D x')⁻¹ *ᵥ D.bracket2 x' *ᵥ star u) (star (K.cd x'))
    rw [q _ _ p, mulVec_mulVec (star u), mulVec_mulVec, mulVec_mulVec, mul_assoc, i.b, mul_nonsing_inv_cancel_left _ _ i.u,
      star_conj_operator_mulVec, star_star, ← toBilin'_apply'] at this
    rw [← dotProduct_mulVec, ← toBilin'_apply']
    exact (FunctionalTranscendence.WronskianJacobian.killingForm_projector_adjoint x' W u).symm.trans this))
  rw [eq_zero_of_annihilated_isotropic w ((killing_symm _ _).trans (k' _ (annihilated_star w))), zero_vecMul]

end PureShimura2.matrixSubring2.P
