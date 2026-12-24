/- Reading edition
Proves chain rules for vector-field derivatives of composed analytic maps, kernel
vanishing criteria for the field, and builds identity-Galois correspondences from
derivative solutions at a point.
-/

import P.SpecialPoints.T.TransportedWittPolynomialSolutions

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.CoordPolynomial
open PureShimura2 PureShimura2.Datum2 PureShimura2.scaleFactor5 PureShimura2.scaleFactor5.ChartVectorFieldCalculus Matrix Complex Filter Topology
open Siegel2 (NonzeroScalarProportional)
open EntrywiseAnalyticAt (domainActionMatrix hasFamilySizeWithAdvice)
open EntrywiseAnalyticAt.P (base_point_mem_domain)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (isAut_of_mem_congruence)

section
variable {D : Datum2} {K : LocalAlgebraicChart D} (H : PointCountHypotheses) {k w r M : ℕ} {θ θ' θ₂ : Vec2 D.n ℝ → Fin r → ℂ} {ψ ψ₂ : Vec2 D.n ℝ → Vec2 D.n ℝ} {J J₂ f f' : ComplexFunction2 D}
  {x y : Vec2 D.n ℝ} {z z' : ℂ × Vec2 D.n ℂ} {ξ : Vec2 D.n ℂ} {d d₂ : HasBoundedDuplicationModel D} {g e : SquareMatrix D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : IntGL D.n}
section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {V : ι → E → E} {Ψ : E → E} {q : E} {a b : ι} {F : E → ℂ}
theorem derivative_comp_eventually (hAnalytic2 : AnalyticAt ℂ Ψ q) (h : AnalyticAt ℂ F (Ψ q)) :
    ∀ᶠ p in 𝓝 q, coordWeight V a (F ∘ Ψ) p = fderiv ℂ F (Ψ p) (fderiv ℂ Ψ p (V a p)) :=
  (hAnalytic2.eventually_analyticAt.and (hAnalytic2.continuousAt.eventually h.eventually_analyticAt)).mono fun p m =>
    congrArg (· (V a p)) (fderiv_comp p m.2.differentiableAt m.1.differentiableAt)
theorem derivative_comp_of_related_fields (hAnalytic2 : AnalyticAt ℂ Ψ q) (r : ∀ᶠ p in 𝓝 q, fderiv ℂ Ψ p (V a p) = V b (Ψ p)) (h : AnalyticAt ℂ F (Ψ q)) :
    coordWeight V a (F ∘ Ψ) =ᶠ[𝓝 q] coordWeight V b F ∘ Ψ := ((derivative_comp_eventually hAnalytic2 h).and r).mono fun _ m => m.1.trans (congrArg _ m.2)
end
include H
theorem projector_vanishes_of_field_zero (d : HasBoundedDuplicationModel D) (hy : y ∈ D.X) {s : ℂ} (h : (K.V z (s, K.cd y)).2 = 0) : D.pm y *ᵥ z.2 = 0 := by
  obtain ⟨t, t', -⟩ := ((H.ch D).1 _ base_point_mem_domain).2 y hy
  obtain ⟨a, a1, a2, rfl, hAWitnessSpec, -⟩ := (H.hBlockEnd D K d).2.2.2.2.2.2.2.2.2 _ ((H.idealUnit D).1 _ (empty2 H.idealUnit t)) _ base_point_mem_domain _ t'
  have := ((H.hBlockEnd D K a).2.2.1 _).1.1 (a2 ▸ (B_unitA_eq_proj K _).symm.trans ((congrArg _ h).trans (mulVec_zero _)))
  rwa [HasBoundedDuplicationModel.τ, a1, hAWitnessSpec, (K.bij.2 _ hy).2.2, show ∀ v : Vec2 D.n ℂ, RingEquiv.refl ℂ ∘ v = v from fun _ => rfl, mulVec_mulVec _ (D.e2 _),
    mul_eq_one_comm.1 (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.e2_neg_mul_self D.mem (t ▸ FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.adjoint_holoProj_eigen D.mem _)), one_mulVec] at this
theorem congruence_invariant_frame_rigidity (d : HasBoundedDuplicationModel D) (hEmbedding6 : IsCompactFactorProjection D e) (hy : y ∈ D.X) {s : ℂ} (n : s ≠ 0) (h : ∀ᶠ x in 𝓝[D.X] y, K.V z (s, K.cd x) = 0) :
    z.1 = 0 ∧ e.map ofReal *ᵥ z.2 = 0 := by
  have a := SpanProjection.defectIdeal hEmbedding6 hy (neg_ne_zero.2 I_ne_zero) (SpanProjection.ad_mulVec_mem_localEigenSpace (y := y)) (fun w m => by exact Eventually.self_of_nhdsWithin (x := y) m hy) z.2
    ((h.and self_mem_nhdsWithin).mono fun x m => by
      have := projector_vanishes_of_field_zero H d m.2 (congrArg Prod.snd m.1)
      rw [FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.holoProj_mulVec_eq, smul_eq_zero_iff_right (by simp), sub_eq_zero] at this
      rw [neg_smul, neg_add_eq_zero]; exact this)
  have b := (chartLinearMap H (s, K.cd y)).map_add (z.1, K.B *ᵥ 0) (0, z.2)
  rw [show (z.1, K.B *ᵥ 0) + (0, z.2) = z by simp] at b
  have := ((h.self_of_nhdsWithin hy).symm.trans b).trans (congrArg₂ (· + ·) (vectorField_on_B_image K _ _ _) (vector_field_vanishes_of_kernel hEmbedding6 a _))
  exact ⟨by simpa [n, Prod.ext_iff] using this, a⟩
theorem exists_trivial_correspondence (d : HasBoundedDuplicationModel D) (hEmbedding6 : IsCompactFactorProjection D e) (B : ExpansionTermIndex 3 k θ) (l : paddedTensor K k θ θ' ψ J x) (i : IsNondegenerate K k θ' x 1) (h : ∀ ξ, ∃ z, polyQbar K k θ θ' ψ J x z ξ) :
    ∃ c : HasBoundedDuplicationModel D, c.σ = .refl ℂ ∧ c.y = x ∧ c.y' = ψ x ∧ ∀ w f, isChartAnalyticAt D f (ψ x) → K.J c w (slashAction w ψ J f) f := by
  have hAnalytic2 := l.hAnalytic2 1
  have ho := theta_coord_holomorphic H B l.mem_hom_iff_intertwines
  have ha := fun i => l.val 1 ▸ analyticAt_hat K (k := k) l.mem_hom_iff_intertwines (ho i) (1 * J x)
  have hInjAtIndex := l.inj ho i
  let R : Submodule ℂ ((ℂ × Vec2 D.n ℂ) × ℂ × Vec2 D.n ℂ) := .ofLinearComb
    {a | ∀ᶠ p in 𝓝 (1, K.cd x), fderiv ℂ (productCoeff K ψ J) p (chartLinearMap H p a.1) = chartLinearMap H (productCoeff K ψ J p) a.2} ⟨0, by simp⟩
    fun _ u _ v a b => (Eventually.and u v).mono fun p m => by simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul, m]
  have hMemROfEventuallyEq : ∀ z z', (∀ i, coordWeight K.V z (K.hat k (θ · i) ∘ productCoeff K ψ J) =ᶠ[𝓝 (1, K.cd x)] coordWeight K.V z' (K.hat k (θ · i)) ∘ productCoeff K ψ J) → (z, z') ∈ R :=
    fun z z' u => by
      filter_upwards [eventually_all.2 u, eventually_all.2 fun i => derivative_comp_eventually (V := K.V) (a := z) hAnalytic2 (ha i), (tendsto_point l.m 1).eventually (l.controlled_approx_of_same_point H),
        (continuous_fst.tendsto (1, K.cd x)).eventually_ne one_ne_zero] with p a b c n
      exact sub_eq_zero.1 ((nondegenerate_one H three_pos dvd_rfl B c.mem_hom_iff_intertwines).nondegenerate_congr H c.mem_hom_iff_intertwines (theta_coord_holomorphic H B c.mem_hom_iff_intertwines) one_ne_zero (mul_ne_zero n c.n) _ fun i =>
        (map_sub _ _ _).trans (sub_eq_zero.2 ((b i).symm.trans (a i))))
  have r1 : ∀ z z', (∀ i, iteratedPderiv4 K k (θ' · i) z =ᶠ[𝓝[D.X] x] slashAction k ψ J (iteratedPderiv4 K k (θ · i) z')) → (z, z') ∈ R := fun z z' u => hMemROfEventuallyEq _ _ fun i =>
    ((JetCorrespondenceAlgebra.derivAlong_congr (l.hat 1).symm).trans (derivative_hat_eventually_eq H l.m (l.holomorphic (ho i)) 1)).trans ((hat_eventuallyEq K l.m ((mapped_derivative_congr (l.exceptionRateNNReal i).symm).trans (u i)) 1).trans
      ((l.hat 1).trans ((l.val 1 ▸ (derivative_hat_eventually_eq H l.mem_hom_iff_intertwines (ho i) _).symm :).comp_tendsto hAnalytic2.continuousAt)))
  have hScalarDiagMemR : ∀ a : ℂ, ((a, 0), (a, 0)) ∈ R := fun a => hAnalytic2.eventually_analyticAt.mono fun p m => by
    have v := fun p => (congrArg (K.V · p) (congrArg (a, ·) (mulVec_zero K.B))).symm.trans (vectorField_on_B_image K a 0 p)
    refine (congrArg _ (v p)).trans (.trans ?_ (v _).symm)
    refine (m.differentiableAt.hasFDerivAt.hasLineDerivAt _).unique ?_
    simp only [HasLineDerivAt, productCoeff, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_zero, add_zero, smul_eq_mul]
    exact (mul_right_comm p.1 a _ ▸ ((hasDerivAt_mul_const _).const_add _).mul_const _).prodMk (hasDerivAt_const _ _)
  have hBracketMemR : ∀ a ∈ R, ∀ b ∈ R, ((0, ad D.L ℂ a.1.2 *ᵥ b.1.2), (0, ad D.L ℂ a.2.2 *ᵥ b.2.2)) ∈ R := fun a u b v => hMemROfEventuallyEq _ _ fun i => by
    have t := fun a (u : a ∈ R) b (v : b ∈ R) => (JetCorrespondenceAlgebra.derivAlong_congr (V := K.V) (x := a.1) (derivative_comp_of_related_fields (V := K.V) (a := b.1) (b := b.2) hAnalytic2 v (ha i))).trans
      (derivative_comp_of_related_fields (b := a.2) hAnalytic2 u (JetCorrespondenceAlgebra.derivAlong_analyticAt (vectorField_analyticAt K) (ha i)))
    filter_upwards [t a u b v, t b v a u, ((ha i).comp hAnalytic2).eventually_analyticAt, hAnalytic2.continuousAt.eventually (ha i).eventually_analyticAt]
      with p p1 p2 hStep16 transpose_mul_killingForm_comm
    exact neg_injective ((((H.valuation_criterion_of_bound D K).2.2.1 _ _ _ _ hStep16).symm.trans (congrArg₂ (· - ·) p1 p2)).trans ((H.valuation_criterion_of_bound D K).2.2.1 _ _ _ _ transpose_mul_killingForm_comm))
  have z0 : ∀ a b, e.map ofReal *ᵥ a = 0 → e.map ofReal *ᵥ b = 0 → ((0, a), (0, b)) ∈ R := fun a b u v => .of_forall fun p =>
    (congrArg _ (vector_field_vanishes_of_kernel hEmbedding6 u p)).trans ((map_zero _).trans (vector_field_vanishes_of_kernel hEmbedding6 v _).symm)
  have hLeftKernel : ∀ z, (z, 0) ∈ R → z.1 = 0 ∧ e.map ofReal *ᵥ z.2 = 0 := fun z u => congruence_invariant_frame_rigidity H d hEmbedding6 l.m one_ne_zero
    ((tendsto_const_nhds.prodMk_nhds (K.hAnalytic2.2 _ l.m)).eventually ((Eventually.and u (hAnalytic2.fderiv.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds hInjAtIndex))).mono fun p m => m.2 (m.1.trans ((map_zero _).trans (map_zero _).symm))))
  have hRightKernel : ∀ z, (0, z) ∈ R → e.map ofReal *ᵥ z.2 = 0 := fun z u => (congruence_invariant_frame_rigidity H d hEmbedding6 l.mem_hom_iff_intertwines l.n (l.exists_finite_valuation_conditions hInjAtIndex (P := fun p => K.V z p = 0)
    (Eventually.mono u fun p m => m.symm.trans ((congrArg _ (map_zero _)).trans (map_zero _))))).2
  obtain ⟨T, hT⟩ := (LinearMap.snd ℂ _ _ ∘ₗ R.subtype).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun a =>
    (h a.2).elim fun z p => ⟨⟨_, add_mem (r1 _ _ p) (hScalarDiagMemR a.1)⟩, by simp⟩)
  let S := LinearMap.fst ℂ _ _ ∘ₗ R.subtype ∘ₗ T ∘ₗ LinearMap.inr ℂ _ _
  obtain ⟨u, hu⟩ : ∃ u : SquareMatrix D.n ℂ, ∀ v, u *ᵥ v = e.map ofReal *ᵥ (S v).2 + (v - e.map ofReal *ᵥ v) := ⟨LinearMap.toMatrix'
    ((e.map ofReal).mulVecLin ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ S + (.id - (e.map ofReal).mulVecLin)), LinearMap.toMatrix'_mulVec _⟩
  have s1 : ∀ v, (((S v).1, u *ᵥ v), (0, v)) ∈ R := fun v => by
    convert add_mem (sub_mem (T (0, v)).2 (z0 _ 0 (hIdem4 hEmbedding6 (S v).2) (mulVec_zero _))) (z0 _ 0 (hIdem4 hEmbedding6 v) (mulVec_zero _)) using 1
    have := LinearMap.congr_fun hT (0, v)
    simp only [LinearMap.comp_apply, LinearMap.snd_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    ext : 2 <;> simp [hu, S, this]
  have c := SpanProjection.squareSlot_map_ofReal hEmbedding6
  have s2 : ∀ v, u *ᵥ v - e.map ofReal *ᵥ u *ᵥ v = v - e.map ofReal *ᵥ v := fun v => by
    rw [hu, mulVec_add, hIdem4 hEmbedding6, add_zero, ← sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (hIdem4 hEmbedding6 _)), add_sub_cancel_left]
  have hBracketSubProjection : ∀ a b, ad D.L ℂ a *ᵥ b - e.map ofReal *ᵥ ad D.L ℂ a *ᵥ b = ad D.L ℂ (a - e.map ofReal *ᵥ a) *ᵥ (b - e.map ofReal *ᵥ b) := fun a b => by
    rw [L.ad_sub, c.ad, sub_mulVec, ← c, ← mulVec_mulVec, hIdem4 hEmbedding6, mulVec_zero, sub_zero, mulVec_sub, mulVec_mulVec, mulVec_mulVec, c]
  have hBracketProjectionAux := fun a b => hLeftKernel _ (by simpa [-mulVec_mulVec] using sub_mem (s1 (ad D.L ℂ a *ᵥ b)) (hBracketMemR _ (s1 a) _ (s1 b)))
  have hm : L.harm D.L u := fun a => mulVec_injective (funext fun b => by
    have := (hBracketProjectionAux a b).2
    rw [mulVec_sub, sub_eq_zero] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_left_inj, s2, this, hBracketSubProjection, hBracketSubProjection, s2, s2])
  replace s1 : ∀ v, ((0, u *ᵥ v), (0, v)) ∈ R := fun v => exists_pth_power_decomp (LinearMap.fst ℂ _ _ ∘ₗ S) (fun a b => (hBracketProjectionAux a b).1) v ▸ s1 v
  have un : IsUnit u.det := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero u.mulVecLin).2
    fun v (o : u *ᵥ v = 0) => by
      have := s2 v
      rwa [hRightKernel (0, v) (o ▸ s1 v :), o, mulVec_zero, sub_zero, sub_zero, eq_comm] at this))
  have hUMulInv := mul_nonsing_inv u un
  have hInvMulU := nonsing_inv_mul u un
  have hi := hm.inv2 hUMulInv
  let c : HasBoundedDuplicationModel D := ⟨.refl ℂ, x, ψ x, u⁻¹, 1 * J x, l.m, l.mem_hom_iff_intertwines, ⟨isUnit_nonsing_inv_det u un, hi⟩, mul_ne_zero one_ne_zero l.n,
    (mul_assoc _ _ _).trans ((fixed_iff_of_transpose_intertwine (L.killing_det_ne_zero D.mem) (transpose_proj_killing x) (transpose_proj_killing _) (g' := u) (by
      rw [← congrArg (· * u) (hi.killingMatrix2 hInvMulU), mul_assoc, hInvMulU, mul_one])).2 (mulVec_injective (funext fun v => ?_)))⟩
  · refine ⟨c, rfl, rfl, rfl, fun w f o => JetCorrespondenceAlgebra.IsGaloisJetCorrespondence.congr ((JetCorrespondenceAlgebra.jet_correspondence_ring_laws _ _ K.V (vectorField_analyticAt K) (.refl ℂ) c.τ _ _).2.2.2.2 _ hAnalytic2 (l.val 1) (fun a => ?_) _
      (analyticAt_hat K l.mem_hom_iff_intertwines o _)) (l.hat 1).symm .rfl⟩
    have := add_mem (hScalarDiagMemR a.1) (s1 (u⁻¹ *ᵥ a.2))
    rw [mulVec_mulVec, hUMulInv, one_mulVec, Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, zero_add, zero_add] at this
    exact this
  have p : D.pm (ψ x) *ᵥ (D.pm (ψ x) *ᵥ v - v) = 0 := by rw [mulVec_sub, mulVec_mulVec, L.lowerProj_idempotent (EntrywiseAnalyticAt.P.point2 l.mem_hom_iff_intertwines), sub_self]
  have q := (((H.valuation_criterion_of_bound D K).2.2.2.2 _ l.mem_hom_iff_intertwines).2 (1 * J x)).1 _ p
  rw [← l.val] at q
  have := projector_vanishes_of_field_zero H d l.m ((congrArg Prod.snd (hInjAtIndex (((s1 _).self_of_nhds.trans q).trans (hScalarDiagMemR _).self_of_nhds.symm))).trans (by simp [chartLinearMap, V_apply]))
  rwa [mulVec_mulVec, mulVec_sub, mulVec_mulVec, sub_eq_zero] at this
end

end PureShimuraBounds2.ThetaCoordinateBounds.CoordPolynomial
