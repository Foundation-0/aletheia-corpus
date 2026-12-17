/- Reading edition
Uses a stabilizing element at the base point and local rigidity to produce derivative
solutions for all vectors, assuming products of transformed coordinates agree up to a
constant.
-/

import P.SpecialPoints.E.EquivariantRigidityOfLocalFunctions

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
include H
variable (B : ExpansionTermIndex 3 k θ)
include B
theorem exists_germ_extension (hEmbedding6 : IsCompactFactorProjection D e) (S : PreservesProjectiveImage d.σ θ) (hx : x ∈ D.X) (h : ∀ v, SubmoduleModel K k θ x (D.pm x *ᵥ v) d.σ) (j : K.IsComponentwiseRelated d k θ θ') (l : paddedTensor K k θ θ' ψ J d.y') :
    ∃ a, FieldInequalityAt K k θ θ d.σ (ψ d.y') a ∧ ∀ w f f', isChartAnalyticAt D f' (ψ d.y') → K.J d w f (slashAction w ψ J f') → K.J a w f f' := by
  obtain ⟨c, c1, c2, finiteness_branch_of_auxiliary_results, hC5⟩ := exists_trivial_correspondence H d hEmbedding6 B l ((nondegenerate_one H three_pos dvd_rfl B d.ok.1).powAct H j) (all H B S hEmbedding6 hx hx h j l)
  obtain ⟨a, a1, -, a3, -, -, -, hA7⟩ := (H.hBlockEnd D K d).2.2.2.2.2.2.2.1 c c2
  have := fun w f f' o j => hA7 w f _ f' j (hC5 w f' o)
  exact ⟨a, ⟨by rw [a1, c1]; rfl, a3.trans finiteness_branch_of_auxiliary_results, fun i => this _ _ _ (theta_coord_holomorphic H B l.mem_hom_iff_intertwines i) (((monomialProduct H (j i)).2.2 _).2 (l.exceptionRateNNReal i))⟩, this⟩
theorem exists_solution_at_base_point {α β} {a : ℕ} {t : ℂ} (a0 : 0 < a) (q : hasFamilySizeWithAdvice D (realMatrix α)) (p : hasFamilySizeWithAdvice D g) (b : hasFamilySizeWithAdvice D β) (b1 : β *ᵥ D.y₀ = D.y₀) (s : realMatrix α * g = g * β)
    (l1 : ∀ u a, isChartAnalyticAt D u D.y₀ → u D.y₀ ≠ 0 → (∀ᶠ y in 𝓝[D.X] D.y₀, u (β *ᵥ y) = a * u y) → ∀ᶠ y in 𝓝[D.X] D.y₀, u y = u D.y₀)
    (routing_lower_bound : ∀ φ : _ → Vec2 D.n ℝ, (∀ i, isChartAnalyticAt D (fun y => K.cd (φ y) i) D.y₀) → (∀ᶠ y in 𝓝[D.X] D.y₀, φ y ∈ D.X ∧ φ (β *ᵥ y) = β *ᵥ φ y) →
      ∃ L : Vec2 K.N ℂ →L[ℂ] Vec2 K.N ℂ, ∀ᶠ y in 𝓝[D.X] D.y₀, K.cd (φ y) = L (K.cd y)) (d : HasBoundedDuplicationModel D) (l : paddedTensor K k θ θ' ψ J D.y₀) (i : IsNondegenerate K k θ' D.y₀ 1)
    (e : ψ D.y₀ = g *ᵥ D.y₀) (h : ∀ᶠ y in 𝓝[D.X] D.y₀, ∀ I : Fin a → Fin r, ∏ m, certificateBoxes D β k (θ' · (I m)) y =
      t * ∏ m, slashAction k ψ J (certificateBoxes D (realMatrix α) k (θ · (I m))) y) (v) : ∃ z, polyQbar K k θ θ' ψ J D.y₀ z (D.pm (g *ᵥ D.y₀) *ᵥ v) := by
  obtain ⟨_, o, -⟩ := B.1
  obtain ⟨O, weight_one, hImageEq20⟩ := (H.hOrderAux D K 3 k r θ three_pos dvd_rfl B _ l.mem_hom_iff_intertwines).2.1
  obtain ⟨J', l', e'⟩ := l.modularAction H d p
  have T := b1 ▸ tendsto_matrix_action_within b base_point_mem_domain
  have j := fun {g} (a : hasFamilySizeWithAdvice D g) {y} (m : y ∈ D.X) => pow_ne_zero k (scaleFactor5.K.spliceComm H.cn a m).1
  have f : realMatrix α *ᵥ ψ D.y₀ = ψ D.y₀ := by rw [e, mulVec_mulVec, s, ← mulVec_mulVec, b1]
  have c : ∀ᶠ y in 𝓝[D.X] D.y₀, g⁻¹ *ᵥ ψ (β *ᵥ y) = β *ᵥ g⁻¹ *ᵥ ψ y := by
    filter_upwards [h, l.controlled_approx_of_same_point H, T.eventually (l.controlled_approx_of_same_point H), T (l.tendsto_nhdsWithin2 H weight_one), l.tendsto_nhdsWithin2 H (tendsto_matrix_action_within q l.mem_hom_iff_intertwines (f.symm ▸ weight_one :))] with y theta_mem_projective_cone y2 hDimSplit hNonvanish12 hFinal28
    have u : NonzeroScalarProportional (θ (ψ (β *ᵥ y))) fun i => certificateBoxes D β k (θ' · i) y := trans7 hDimSplit.admissible_of_choice ⟨_, inv_ne_zero (j b y2.m), funext fun i => div_eq_inv_mul _ _⟩
    rw [hImageEq20 _ hNonvanish12 _ hFinal28 (trans7 u (symm11 (trans7 ⟨_, div_ne_zero (pow_ne_zero k y2.n) (j q y2.mem_hom_iff_intertwines), funext fun i => by
      simp only [slashAction, certificateBoxes, Pi.smul_apply, smul_eq_mul]; ring⟩ (proportional_of_products_eq (a := fun i => slashAction k ψ J (certificateBoxes D (realMatrix α) k (θ · i)) y) a0
        (u.elim fun s w => w.2 ▸ smul_ne_zero w.1 (o.model.ne _ hDimSplit.mem_hom_iff_intertwines)) theta_mem_projective_cone)))), mulVec_mulVec, mulVec_mulVec,
      ← mul_nonsing_inv_cancel_right g (realMatrix α) p.1.1, s, mul_assoc g, nonsing_inv_mul_cancel_left _ _ p.1.1]
  obtain ⟨L, hL⟩ := routing_lower_bound _ l'.p ((l'.e.and c).mono fun _ m => ⟨m.1.1, m.2⟩)
  have hItMem := ((H.it D _).2.1 _ base_point_mem_domain l'.j).1
  have c' : ∀ᶠ y in 𝓝[D.X] D.y₀, J' y = J' D.y₀ := eventually_eq_of_pow_eq (mul_pos B.2.1 a0) hItMem (l1 (J' ^ (k * a)) t ((chartAnalytic_iff_analyticAt K base_point_mem_domain).2
    (((chartAnalytic_iff_analyticAt K base_point_mem_domain).1 l'.j).pow _)) (pow_ne_zero _ l'.n) (by
      filter_upwards [h, e', l'.controlled_approx_of_same_point H, T.eventually l'.e, c] with y theta_mem_projective_cone y2 hDimSplit hNonvanish12 hFinal28
      obtain ⟨i, n⟩ := Function.ne_iff.1 (o.model.ne _ (p.2 _ (b.2 _ hDimSplit.mem_hom_iff_intertwines)))
      have g1 := fun y => ModPFrobenius.CayleyParametrization.automorphy_eq_det_formula (y := y) H.ch (isAutomorphism_map_ofReal b.1).2 ((PureShimura2.L.complexify_mulVec2 β _).symm.trans (congrArg permutationTags b1))
      have := theta_mem_projective_cone fun _ => i
      rw [Fin.prod_const, Fin.prod_const, y2, slashAction, scaleFactor5.K.slash_slash_eq_slash_mul H.cn _ p hDimSplit.mem_hom_iff_intertwines, s, ← scaleFactor5.K.slash_slash_eq_slash_mul H.cn _ b hDimSplit.mem_hom_iff_intertwines, certificateBoxes, hNonvanish12.2, hFinal28, certificateBoxes,
        (g1 _ hDimSplit.mem_hom_iff_intertwines).trans (g1 _ hDimSplit.m).symm, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_pow, mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul] at this
      exact mul_right_cancel₀ (pow_ne_zero _ (div_ne_zero (div_ne_zero n (j p (b.2 _ hDimSplit.mem_hom_iff_intertwines))) (j b hDimSplit.m))) this))
  have E : ∀ w i, ∀ᶠ y in 𝓝[D.X] D.y₀, iteratedPderiv4 K k (θ' · i) (0, K.B *ᵥ w) y = J' y ^ k * iteratedPderiv4 K k (certificateBoxes D g k (θ · i)) (0, K.B *ᵥ L w) (g⁻¹ *ᵥ ψ y) :=
    fun w i => by
      filter_upwards [eventually_eventually_nhdsWithin.2 (hL.and (c'.and l'.e)), l'.controlled_approx_of_same_point H, c', hL] with y theta_mem_projective_cone y2 hDimSplit hNonvanish12
      have a := analyticAt_hat K (k := k) y2.mem_hom_iff_intertwines (matrix_action_holomorphic (k := k) H d K p y2.mem_hom_iff_intertwines (theta_coord_holomorphic H B (p.2 _ y2.mem_hom_iff_intertwines) i)) 1
      have : K.hat k (θ' · i) =ᶠ[𝓝 (1, K.cd y)] J' D.y₀ ^ k • K.hat k (certificateBoxes D g k (θ · i)) ∘ (ContinuousLinearMap.id ℂ ℂ).prodMap L := by
        filter_upwards [(tendsto_point y2.m 1).eventually theta_mem_projective_cone, (continuous_snd.tendsto (1, K.cd y)).eventually (K.op.1.mem_nhds (K.bij.2 y y2.m).1)]
          with u m m'
        have := hat_eq_pow_mul (K := K) (k := k) (s := u.1) (f := certificateBoxes D g k (θ · i)) m.2.2.1
        rw [m.1, (K.bij.1 _ m').2] at this
        exact .trans (by rw [LocalAlgebraicChart.hat, m.2.2.2, m.2.1]; exact mul_left_comm _ _ _) (congrArg (_ * ·) this).symm
      rw [hNonvanish12] at a
      simp only [iteratedPderiv4, coordWeight, vectorField_on_B_image, mul_zero, hDimSplit, hNonvanish12, this.fderiv_eq]
      rw [((a.differentiableAt.hasFDerivAt.comp (1, K.cd y) ((ContinuousLinearMap.id ℂ ℂ).prodMap L).hasFDerivAt).const_smul _).fderiv]
      rfl
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero L.toLinearMap).2 fun w (z : L w = 0) =>
    congrArg Prod.snd (i (0, w) fun m => by
      simpa only [iteratedPderiv4, coordWeight, vectorField_on_B_image, mul_zero, z, Prod.mk_zero_zero, map_zero] using (E w m).self_of_nhdsWithin base_point_mem_domain)) (mulVecCLM K (g⁻¹.map ofReal *ᵥ v))
  refine ⟨_, fun m => ((E w m).and (e'.and l'.e)).mono fun y u => u.1.trans ?_⟩
  rw [u.2.1, mapped_derivative_action_comm H p u.2.2.1 (theta_coord_holomorphic H B (p.2 _ u.2.2.1) m), show L w = _ from hw, B_unitA_eq_proj, mulVec_mulVec _ (g.map ofReal),
    (ModPFrobenius.CayleyParametrization.equivariant_conj_projectors (isAutomorphism_map_ofReal p.1).2 (PureShimura2.L.complexify_mulVec2 g _).symm).1, mulVec_mulVec v, mul_assoc, map_mul_map_inv_eq_one p, mul_one, slashAction]
omit B in
theorem consistency_main : CompatibleLiftAtFixedPoint := fun D K k r θ B σ e α N a r' η c hc n hEmbedding6 hFixed hFixedAux B' hBPrime sc p S p1 p2 => by
  have a0 := Nat.pos_of_mul_pos_left B'.2.1
  obtain ⟨_, o, -⟩ := B.1
  obtain ⟨_, o', -⟩ := B'.1
  have q := scaleFactor5.K.isGood_realMatrix_of_rational n.1.1
  have f : realMatrix α *ᵥ c = c := n.2.2.1
  obtain ⟨g, β, hG, b, rfl, b1, s, l1, routing_lower_bound⟩ := exists_linearizing_data H K hc n
  have hCnProp := ((H.cn D).2.1 g hG).1
  have i : g⁻¹ *ᵥ g *ᵥ D.y₀ = D.y₀ := by rw [mulVec_mulVec, nonsing_inv_mul g hG.1.1, one_mulVec]
  let d : HasBoundedDuplicationModel D := ⟨σ, _, _, _, 1, hc, base_point_mem_domain, isAutomorphism_map_ofReal hCnProp.1, one_ne_zero, by
    have : ∀ i j, σ (D.complexAdjoint (g *ᵥ D.y₀) i j) = D.complexAdjoint (g *ᵥ D.y₀) i j := fun i j => by simp [Datum2.complexAdjoint, ad, Matrix.sum_apply, permutationTags, sc]
    rw [show (D.bracket2 _).map σ = D.bracket2 (g *ᵥ D.y₀) from Matrix.ext fun i j => by simp [Datum2.bracket2, sq, mul_apply, this, hBPrime, map_ofNat],
      ← (ModPFrobenius.CayleyParametrization.equivariant_conj_projectors (isAutomorphism_map_ofReal hCnProp.1).2 ((PureShimura2.L.complexify_mulVec2 _ _).symm.trans (congrArg permutationTags i))).2, mul_assoc, FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.antiholoProj_idempotent (EntrywiseAnalyticAt.P.point2 hc)]⟩
  have pp := fun x m y m' => proportional_of_power_proportional (x := x) (y := y) a0 p1 m m' (o.model.ne x m)
  have S' : PreservesProjectiveImage d.σ θ := fun y m => (S y m).imp (.imp fun x u => ⟨u.1, pp x u.1 y m u.2⟩) (.imp fun x u => ⟨u.1, pp y m x u.1 u.2⟩)
  obtain ⟨θ', ψ, J, j, l, e1⟩ := expansion_transfer (K := K) H B (mul_one k).symm three_pos dvd_rfl B S' hc (pp _ hc _ hc p)
  obtain ⟨η', ψ', J', j', l', e2⟩ := expansion_transfer (K := K) (d := d) H B rfl hFixed hFixedAux B' S hc p
  obtain ⟨t, t0, u⟩ := exists_consistency_pow H j' l'.e p1
  rw [mul_one] at u
  obtain ⟨O, weight_one, hImageEq20⟩ := (H.hOrderAux D K 3 k r θ three_pos dvd_rfl B _ hc).2.1
  have c1 : ∀ᶠ y in 𝓝[D.X] d.y', ψ y ∈ D.X ∧ η' y = (J y ^ (k * a) * t⁻¹) • η (ψ y) := by
    filter_upwards [l.controlled_approx_of_same_point H, l'.e, eventually_all.2 fun I => ((monomialProduct H (consistency_of_power_family j I)).2.2 _).1 (u I), l.tendsto_nhdsWithin2 H (e1.symm ▸ weight_one :),
      l'.tendsto_nhdsWithin2 H (e2.symm ▸ weight_one :)] with y theta_mem_projective_cone y2 hDimSplit hNonvanish12 hFinal28
    have n := o.model.ne _ theta_mem_projective_cone.mem_hom_iff_intertwines
    have h := (theta_mem_projective_cone.e.self_of_nhdsWithin theta_mem_projective_cone.m).2
    have r := hImageEq20 _ hFinal28 _ hNonvanish12 (trans7 (proportional_of_products_eq a0 (h ▸ smul_ne_zero (pow_ne_zero k theta_mem_projective_cone.n) n) hDimSplit) (symm11 theta_mem_projective_cone.admissible_of_choice))
    obtain ⟨i, n⟩ := Function.ne_iff.1 n
    have := hDimSplit fun _ => i
    simp only [hVertical, Fin.prod_const, h, r, Pi.smul_apply, smul_eq_mul, mul_pow, ← pow_mul, mul_one] at this
    exact ⟨theta_mem_projective_cone.mem_hom_iff_intertwines, by rw [mul_right_cancel₀ (pow_ne_zero a n) this, mul_comm t, mul_inv_cancel_right₀ t0, y2.2, r]⟩
  obtain ⟨t', -, u'⟩ := exists_consistency_pow H j' c1 p2
  rw [mul_one] at u'
  obtain ⟨m, m1, hRhoInvMulRho, hBound2, hMul, hStep⟩ := exists_translation_datum (K := K) H d q hc
  obtain ⟨n, n1, neg_one_zpow_mul_self3, hSubLe7, hPeriod2, hPeriodAux⟩ := exists_translation_datum (K := K) H d b base_point_mem_domain
  obtain ⟨x, x1, hScaledCLe, hCubicBound, hDeltaLe, -, hNPos⟩ := (H.hBlockEnd D K n).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, hV4, -, -, hBlockEq7⟩ := (H.hBlockEnd D K m).2.2.2.2.2.2.2.1 d (hBound2.trans f).symm
  obtain ⟨w, hWidthBound, hTwoMulDist, ternaryWeights, hScaleLe, -, -, hAddBound⟩ := (H.hBlockEnd D K v).2.2.2.2.2.2.2.1 x (hScaledCLe.trans ((hSubLe7.trans b1).trans v3.symm))
  have hScaledEq : K.IsComponentwiseRelated d k (translateFamily D α k θ) fun y i => (w.s / d.s) ^ k * certificateBoxes D β k (θ' · i) y := fun i => target_matches H (by rw [hWidthBound, v1, x1, m1, n1]; rfl)
    (hTwoMulDist.trans (v2.trans hRhoInvMulRho)) (ternaryWeights.trans (hCubicBound.trans neg_one_zpow_mul_self3)) (by
      rw [hScaleLe, hDeltaLe, hV4, x1, n1, hPeriod2, hMul, show ((realMatrix α).map ofReal).map d.σ = (realMatrix α).map ofReal from Matrix.ext fun i j => by simp [realMatrix]]
      refine (congrArg ((β.map ofReal)⁻¹ * ·) ?_).trans (nonsing_inv_mul_cancel_left _ _ (isAutomorphism_map_ofReal b.1).1)
      change g⁻¹.map ofReal * (realMatrix α).map ofReal = _ * g⁻¹.map ofReal
      rw [← genericFiberMap, ← genericFiberMap, ← mul_nonsing_inv_cancel_right g (realMatrix α) hG.1.1, s, mul_assoc g, nonsing_inv_mul_cancel_left _ _ hG.1.1])
    (hAddBound _ _ _ _ (hBlockEq7 _ _ _ _ (hStep k _ (theta_coord_holomorphic H B (q.2 _ hc) i)) (j i)) ((hNPos _ _ _).1 (hPeriodAux k _ ((congrArg _ b1).mpr (monomialProduct H (j i)).2.1))))
  have s0 := div_ne_zero w.ok.2.2.2.1 d.ok.2.2.2.1
  have P : ∀ v, SubmoduleModel K k θ _ (D.pm _ *ᵥ v) σ := fun v => (exists_solution_at_base_point H B (t := t' * t⁻¹ / ((w.s / d.s) ^ k) ^ a) a0 q hG b b1 s l1 routing_lower_bound d l
    ((nondegenerate_one H three_pos dvd_rfl B hc).powAct H j) e1 ((eventually_all.2 fun I => ((monomialProduct H (consistency_of_power_family hScaledEq I)).2.2 _).1 (u' I)).mono fun y h I => by
      have := h I
      simp only [hVertical, translateFamily, slashAction, Finset.prod_mul_distrib, Fin.prod_const] at this ⊢
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ s0)), mul_comm, this]
      ring) v).elim fun z h => ⟨d, _, _, _, z, rfl, j, l, e1, h⟩
  obtain ⟨x₀, ⟨theta_mem_projective_cone, y2, hDimSplit⟩, hNonvanish12⟩ := exists_germ_extension H B hEmbedding6 S' hc P j l
  have hη := fun x m i => chartAnalytic_smul (holomorphic H (x := x) (B'.2.2.1 i).1 m) t⁻¹
  obtain ⟨f', f1, f2⟩ := H.ignoreExtra D K _ _ _ B x₀ θ _ _ (fun _ => a) (fun i => (η · i)) ModularDescentOfCorrespondences.nhdsWithin_self (H.hDistLe6 D _ base_point_mem_domain).2.1 (fun x m => by
    obtain ⟨c, _, _, _, s, j, l, rfl⟩ := exists_rat_retraction (K := K) H B S' m
    exact theta_mem_projective_cone.trans s.symm ▸ (exists_germ_extension H B hEmbedding6 (s ▸ S') hc (s ▸ P) j l).imp fun _ => And.left) x₀.ok.2.1 hDimSplit
    fun i => (ModularDescentOfCorrespondences.growthRate H.cn H.haStep H.finiteIndex hFixed (B'.2.2.1 i) (one_mem _)).2
  have R : ∀ x ∈ D.X, ∃ c : HasBoundedDuplicationModel D, c.σ = σ ∧ c.y' = x ∧ K.IsComponentwiseRelated c k θ θ ∧ K.IsComponentwiseRelated c (k * a) η (t⁻¹ • η) := fun x m => (f2 x m).imp fun c z =>
    ⟨z.1.1.trans theta_mem_projective_cone, z.1.2.1, z.1.2.2, fun i => ModularDescentOfCorrespondences.jetCorrespondence_congr H.hBlockEnd (z.2 i) (fun _ _ => rfl) ((H.it D _).2.2 _ _ ModularDescentOfCorrespondences.nhdsWithin_self
      isPreconnected_connectedComponentIn (fun y m => ⟨(f2 y m).elim fun d z => z.1.2.1 ▸ (monomialProduct H (z.2 i)).2.1, hη y m i⟩) _ x₀.ok.2.1
        (((monomialProduct H (f1 i)).2.2 _).1 (hNonvanish12 _ _ _ (hη _ l.mem_hom_iff_intertwines i) (((monomialProduct H (j' i)).2.2 _).2 (c1.mono fun y m => (congrFun m.2 i).trans (mul_assoc _ _ _))))))⟩
  have t1 := inv_ne_zero t0
  refine fun y hy => ⟨?_, (R y hy).imp fun c z => ⟨z.1, z.2.1, z.2.2.1, _, t1, z.2.2.2⟩⟩
  obtain ⟨x, hx, z⟩ := (S y hy).1
  obtain ⟨c, rfl, rfl, c2, finiteness_branch_of_auxiliary_results⟩ := R x hx
  obtain ⟨δ, m, z⟩ := (o'.sep _ hy _ c.ok.1).1 (proportional_of_ring_auto _ (trans7 z (trans7 ⟨_, t1, rfl⟩ (ModularDescentOfCorrespondences.proportional_theta_at_correspondence H.hBlockEnd finiteness_branch_of_auxiliary_results))))
  obtain ⟨n, n1, neg_one_zpow_mul_self3, hSubLe7, hPeriod2⟩ := ModularDescentOfCorrespondences.sigma_equivariant (K := K) H.hcLe2 H.hBlockEnd c (ModularDescentOfCorrespondences.roundedWeight_le_scaled hFixedAux m) hy
  obtain ⟨v, v1, v2, -, -, -, -, hBlockEq7⟩ := (H.hBlockEnd D K n).2.2.2.2.2.2.2.1 c (z.trans hSubLe7.symm)
  have := fun M k f f' (u : D.IsAutomorphicForm M k f) (o : δ ∈ D.level2 M) => hBlockEq7 k f f f' (ModularDescentOfCorrespondences.jetCorrespondence_congr H.hBlockEnd (hPeriod2 k f (holomorphic H u.1 (z ▸ c.ok.1)))
    (fun _ => ModularDescentOfCorrespondences.slash_eq_of_congruence H.cn u o) fun _ _ => rfl)
  exact ⟨v, by rw [v1, n1]; rfl, v2.trans neg_one_zpow_mul_self3, fun i => this _ _ _ _ (B.2.2.1 i) (ModularDescentOfCorrespondences.roundedWeight_le_scaled hFixedAux m) (c2 i), _, t1,
    fun i => this _ _ _ _ (B'.2.2.1 i) m (finiteness_branch_of_auxiliary_results i)⟩
end

end PureShimuraBounds2.ThetaCoordinateBounds.CoordPolynomial
