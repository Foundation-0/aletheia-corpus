/- Reading edition
Proves local left inverses for analytic maps with injective derivative, extensionality of
conjugation data, invariance of forms under level three congruence, and comparison of
compatible data up to congruence.
-/

import P.PureShimura.L.LocalChartAnalyticity

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.Ab
open Matrix Complex Filter Topology PureShimura2.EntrywiseAnalyticAt.P
open EntrywiseAnalyticAt (domainActionMatrix)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (isAut_of_mem_congruence)
variable {D : Datum2} (K : LocalAlgebraicChart D) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (idealUnit : N.domainAutomorphismProperties) (hcLe2 : torsionLevelFromThreeBounds) (hBlockEnd : ConjugationDataLaws) {k : ℕ} {f g f' : ComplexFunction2 D} {y : Vec2 D.n ℝ}
  {β γ : IntGL D.n}

theorem exists_local_left_inverse {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Φ : E → F} {a : E} (h : AnalyticAt ℂ Φ a) (i : Function.Injective (fderiv ℂ Φ a)) :
    ∃ Ψ : F → E, ∀ᶠ x in 𝓝 a, Ψ (Φ x) = x := by
  obtain ⟨L, hL⟩ := (fderiv ℂ Φ a).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  have : HasStrictFDerivAt (L ∘ Φ) (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) a :=
    ((LinearMap.toContinuousLinearMap L).hasStrictFDerivAt.comp a h.hasStrictFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v)
  exact ⟨fun z => this.localInverse _ _ _ (L z), this.eventually_left_inverse⟩
theorem datum_ext {c d : HasBoundedDuplicationModel D} (h1 : c.σ = d.σ) (h2 : c.y = d.y) (h3 : c.y' = d.y') (h4 : c.h = d.h) (z : K.lam d ≠ 0)
    (h5 : K.lam c = K.lam d) : c = d := by
  obtain ⟨σ, y, y', h, s, o⟩ := c
  obtain ⟨σ₁, y₁, hyOne, h₁, s₁, o₁⟩ := d
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  obtain rfl : s = s₁ := mul_right_cancel₀ (right_ne_zero_of_mul z) h5
  rfl
theorem arithmeticAction_inv_apply (γ : IntGL D.n) (y : Vec2 D.n ℝ) : act2 γ⁻¹ (act2 γ y) = y := by rw [← arithmeticAction_mul_apply, inv_mul_cancel, arithmeticAction_one_apply]

section
include cn
theorem certificateBoxes_comp (h : γ ∈ D.level2 3) (hy : y ∈ D.X) : EntrywiseAnalyticAt.certificateBoxes D γ k (EntrywiseAnalyticAt.certificateBoxes D β k f) y = EntrywiseAnalyticAt.certificateBoxes D (β * γ) k f y := by
  rw [EntrywiseAnalyticAt.certificateBoxes, EntrywiseAnalyticAt.certificateBoxes, EntrywiseAnalyticAt.certificateBoxes, arithmeticAction_mul_apply, action_mul6, (finite_coord_valuations_below_one cn (isAut_of_mem_congruence h) hy).2.1, mul_pow, div_div]
theorem certificateBoxes_inv_cancel (h : γ ∈ D.level2 3) (hy : y ∈ D.X) : EntrywiseAnalyticAt.certificateBoxes D γ⁻¹ k (EntrywiseAnalyticAt.certificateBoxes D γ k f) y = f y := by
  rw [certificateBoxes_comp cn (inv_mem h) hy, mul_inv_cancel, EntrywiseAnalyticAt.certificateBoxes, arithmeticAction_one_apply, show domainActionMatrix D 1 = 1 from HermitianTransfer.B.cast_integral_matrix_one, matrixPointMap_one cn hy, one_pow, div_one]
theorem slash_eq_of_invariant (m : D.IsAutomorphicForm 3 k f) (h : γ ∈ D.level2 3) (hy : y ∈ D.X) : EntrywiseAnalyticAt.certificateBoxes D γ k f y = f y :=
  (congrArg (· / _) (m.2 γ h y hy)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k (finite_coord_valuations_below_one cn (isAut_of_mem_congruence h) hy).1))
end
include K hcLe2 in
theorem lifted_action_eq (h : γ ∈ D.level2 3) (hy : y ∈ D.X) : modularAction D (domainActionMatrix D γ) y = act2 γ y :=
  (hcLe2 D K _ (integral_automorph_props (isAut_of_mem_congruence h)).1 y hy _ ((integral_automorph_props (isAut_of_mem_congruence h)).2.2 y hy)).1

include hBlockEnd
theorem j_left_iff_eventuallyEq {c : HasBoundedDuplicationModel D} (h : K.J c k f f') : K.J c k g f' ↔ f =ᶠ[𝓝[D.X] c.y] g := by
  obtain ⟨d, -, -, e, -, -, i⟩ := (hBlockEnd D K c).2.2.2.2.2.2.1
  rw [i, ← e]
  exact ((hBlockEnd D K d).2.2.2.1 _ _ _ ((i _ _ _).1 h)).2.2.2.1 g
include cn hcLe2
theorem slotDegree (d : HasBoundedDuplicationModel D) (h : γ ∈ D.level2 3) : ∃ d' : HasBoundedDuplicationModel D, d'.σ = d.σ ∧ d'.y' = d.y' ∧
    ∀ k f g, K.J d k (EntrywiseAnalyticAt.certificateBoxes D γ k f) g → K.J d' k f g := by
  have m := arithmeticAction_mem_of_terms (isAut_of_mem_congruence h) d.ok.1
  have a := integral_automorph_props (isAut_of_mem_congruence (inv_mem h))
  obtain ⟨t, t1, t2, hEstimate13, zilber_pink_of_orthogonal_to_both, hLast⟩ := (hBlockEnd D K d).2.2.2.2.2.2.2.2.2 _ a.1 _ m _ (a.2.2 _ m)
  rw [arithmeticAction_inv_apply] at hEstimate13
  obtain ⟨-, -, -, -, -, -, -, cm, hCompat50, -⟩ := hBlockEnd D K t
  obtain ⟨u, u1, -, hMemCover2, -, -, -, hFiberEq4⟩ := cm d hEstimate13.symm
  refine ⟨u, by rw [u1, t1]; rfl, hMemCover2, fun k f g j => hFiberEq4 _ _ _ _ (((hCompat50 t1).2 _ _ _).2 ⟨hEstimate13 ▸ ((hBlockEnd D K d).2.2.2.1 _ _ _ j).1,
    eventually_mem_nhdsWithin.mono fun x hx => ?_⟩) j⟩
  rw [hLast, one_pow, one_smul, zilber_pink_of_orthogonal_to_both, weightedPullback, lifted_action_eq K hcLe2 (inv_mem h) hx]
  exact (certificateBoxes_inv_cancel cn h hx).symm

include idealUnit
theorem congruent_data_compare (hProjLaws : CompactProjectionLaws) (intervalProjection2 : LocalImmersionStatement) {r : ℕ} {θ θ' : Vec2 D.n ℝ → Fin r → ℂ} (B : ExpansionTermIndex 3 k θ) {e : SquareMatrix D.n ℝ} (hEmbedding6 : IsCompactFactorProjection D e) {c d : HasBoundedDuplicationModel D}
    (hRowCurrent : K.IsComponentwiseRelated c k θ θ') (hσ : d.σ = c.σ) (hy : d.y' = c.y') (hRowNext : K.IsComponentwiseRelated d k θ θ') : (∃ β ∈ D.level2 3, d.y = act2 β c.y) ∧
    ∀ β ∈ D.level2 3, d.y = act2 β c.y → K.lam d ^ k = K.lam c ^ k ∧
      c.h * (e.map ofReal).map c.σ = d.h * domainActionMatrix D β * (e.map ofReal).map c.σ ∧
        ∀ j f f', K.J d (k * j) f f' → K.J c (k * j) (EntrywiseAnalyticAt.certificateBoxes D β (k * j) f) f' := by
  obtain ⟨I, inj, -⟩ := intervalProjection2 D K k r θ B d.y d.ok.1
  obtain ⟨⟨𝒯, b, -⟩, -, hBSpec, -⟩ := B
  obtain ⟨i, hOneLeITwo, hAlphaLe, hOneLeSecond, hScaledSecondLe, hSecondCubicLe, hBlockDvd⟩ := (hBlockEnd D K d).2.2.2.2.2.2.1
  obtain ⟨t, t1, t2, hEstimate13, zilber_pink_of_orthogonal_to_both, -, hTSeventh, hTail⟩ := (hBlockEnd D K c).2.2.2.2.2.2.2.1 i (hAlphaLe.trans hy)
  have hSigmaRefl : t.σ = .refl ℂ := by rw [t1, hOneLeITwo, hσ]; exact c.σ.self_trans_symm
  obtain ⟨-, -, -, -, -, -, -, cm, hCompat50, -⟩ := hBlockEnd D K t
  obtain ⟨tr, hTrace⟩ := hCompat50 hSigmaRefl
  rw [t2, hEstimate13, hOneLeSecond] at tr hTrace
  have ta := t.ok.2.2.1
  have hθ : ∀ᶠ x in 𝓝[D.X] c.y, θ x = (K.lam t ^ k / D.idx5 t.h x ^ k) • θ (modularAction D t.h x) :=
    (eventually_all.2 fun a => ((hTrace _ _ _).1 (hTail _ _ _ _ (hRowCurrent a) ((hBlockDvd _ _ _).1 (hRowNext a)))).2).mono fun x h => funext fun a =>
      (h a).trans (by simp only [weightedPullback, Pi.smul_apply, smul_eq_mul]; ring)
  obtain ⟨m0, m1, hMTwo, -⟩ := hcLe2 D K t.h ta c.y c.ok.1 d.y tr
  have pr : Tendsto (fun x => (t.h, x)) (𝓝[D.X] c.y) (𝓝 t.h ×ˢ 𝓝[D.X] c.y) := tendsto_const_nhds.prodMk tendsto_id
  have mt : Tendsto (modularAction D t.h) (𝓝[D.X] c.y) (𝓝[D.X] d.y) := fun O hO => (pr.eventually (m1 O hO)).mono fun x h => (h ta).2
  have h0 := hθ.self_of_nhdsWithin c.ok.1
  rw [m0] at h0
  have s0 := left_ne_zero_of_smul (h0.symm.trans_ne (b.model.ne _ c.ok.1))
  refine ⟨(b.sep _ c.ok.1 _ d.ok.1).1 ⟨_, inv_ne_zero s0, by rw [h0, inv_smul_smul₀ s0]⟩, fun β hβ eβ => ?_⟩
  have a := isAut_of_mem_congruence hβ
  have law : ∀ x ∈ D.X, θ (act2 β x) = D.idx5 (domainActionMatrix D β) x ^ k • θ x := fun x hx => funext fun l => (hBSpec l).2 β hβ x hx
  have μ1 : D.idx5 (domainActionMatrix D β) c.y ^ k * (K.lam t ^ k / D.idx5 t.h c.y ^ k) = 1 := smul_left_injective ℂ (b.model.ne _ d.ok.1) (by
    beta_reduce
    rw [one_smul, mul_smul, ← h0, ← law _ c.ok.1, eβ])
  obtain ⟨Ψ, hΨ⟩ := exists_local_left_inverse (AnalyticAt.pi fun l => (analyticAt_fst.pow 1).mul (((chart_analytic_iff_analyticAt_pt K.toThetaCoordinateChange d.ok.1).1
    ((hBlockEnd D K d).2.2.2.1 _ _ _ (hRowNext (I l))).1).comp_of_eq analyticAt_snd rfl)) inj
  have cd := (K.hAnalytic2.2 _ d.ok.1).tendsto
  have T1 := (tendsto_const_nhds (x := (1 : ℂ))).prodMk_nhds (cd.comp (show Tendsto (act2 β) (𝓝[D.X] c.y) (𝓝[D.X] d.y) from eβ ▸
    (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin fun x => arithmeticAction_mem_of_terms a))
  have hTendsto := (((continuousOn_of_holomorphic2 K.toThetaCoordinateChange (matrixPointMap_mem_polyGrowth cn (domainActionMatrix D β)).1 _ c.ok.1).tendsto.pow k).mul ((tendsto_const_nhds (x := K.lam t ^ k)).div
    ((hMTwo.comp pr).pow k) (pow_ne_zero k ((cn D).1 _ ta _ c.ok.1 _ tr).1))).prodMk_nhds (cd.comp mt)
  rw [μ1] at hTendsto
  have a' := integral_automorph_props (isAut_of_mem_congruence (inv_mem hβ))
  have fx := ((hProjLaws D e hEmbedding6).2.2.2 _ c.ok.1).2 (domainActionMatrix D β⁻¹ * t.h) ⟨by rw [det_mul]; exact a'.1.1.mul ta.1, L.harm.mul a'.1.2 ta.2⟩ (by
    filter_upwards [T1.eventually hΨ, hTendsto.eventually hΨ, hθ, pr.eventually (m1 _ univ_mem), self_mem_nhdsWithin]
      with x e1 e2 e3 eventually_chart_bound hx
    have eventually_chart_bound : N.movesTo D t.h x (modularAction D t.h x) := (eventually_chart_bound ta).1
    have p1 := (K.bij.2 _ (arithmeticAction_mem_of_terms a hx)).2.1
    have p2 := (K.bij.2 _ eventually_chart_bound.1).2.1
    have hCdEq : K.cd (modularAction D t.h x) = K.cd (act2 β x) := congrArg Prod.snd (e2.symm.trans ((congrArg Ψ (funext fun l => by
      change _ ^ 1 * θ (K.pt (K.cd (modularAction D t.h x))) (I l) = 1 ^ 1 * θ (K.pt (K.cd (act2 β x))) (I l)
      rw [p1, p2, law x hx, e3, pow_one, pow_one, one_mul]
      exact mul_assoc _ _ _)).trans e1))
    rw [p2.symm.trans ((congrArg K.pt hCdEq).trans p1)] at eventually_chart_bound
    have := ((((idealUnit D).2.2 x hx).2.2.2 _ _ ta eventually_chart_bound).2.1 _ _ a'.1).1 (a'.2.2 _ eventually_chart_bound.1)
    rwa [arithmeticAction_inv_apply] at this)
  have he : t.h * e.map ofReal = domainActionMatrix D β * e.map ofReal := by
    conv_rhs => rw [← fx, ← mul_assoc, ← mul_assoc, show domainActionMatrix D β * domainActionMatrix D β⁻¹ = 1 from (HermitianTransfer.B.cast_integral_matrix_inv_products β).1, one_mul]
  have hm := fun x hx => ((hProjLaws D e hEmbedding6).2.2.2 x hx).1 _ _ he
  rw [(hm _ c.ok.1).2, mul_div_cancel₀ _ (pow_ne_zero k (finite_coord_valuations_below_one cn a c.ok.1).1)] at μ1
  have Λ : d.σ (K.lam t) * K.lam d = K.lam c := by rw [hTSeventh, map_mul, hOneLeITwo, RingEquiv.apply_symm_apply, mul_assoc, hSecondCubicLe, mul_one]
  have hMapSymm : ∀ A : SquareMatrix D.n ℂ, (A.map d.σ.symm).map d.σ = A := fun A => Matrix.ext fun _ _ => d.σ.apply_symm_apply _
  have H : d.h * t.h.map d.σ = c.h := by rw [zilber_pink_of_orthogonal_to_both, hScaledSecondLe, hOneLeITwo, Matrix.map_mul, hMapSymm, hMapSymm, mul_nonsing_inv_cancel_left _ _ d.ok.2.2.1.1]
  refine ⟨by rw [← Λ, mul_pow, ← map_pow, μ1, map_one, one_mul], ?_, fun j f f' h => ?_⟩
  · rw [← H, ← hσ, mul_assoc, ← Matrix.map_mul, he, Matrix.map_mul, mul_assoc,
      show (domainActionMatrix D β).map d.σ = domainActionMatrix D β from Matrix.ext fun _ _ => map_intCast d.σ _]
  · obtain ⟨u, u1, huSecond, hMemCover2, u4, -, huSeventh, hFiberEq4⟩ := cm d (hEstimate13.trans hOneLeSecond).symm
    rw [← datum_ext K (c := u) (d := c) (by rw [u1, hSigmaRefl, hσ]; rfl) (huSecond.trans t2) (hMemCover2.trans hy) (u4.trans H) (hBlockEnd D K c).1 (huSeventh.trans Λ)]
    refine hFiberEq4 _ _ _ _ ((hTrace _ _ _).2 ⟨((hBlockEnd D K d).2.2.2.1 _ _ _ h).1, eventually_mem_nhdsWithin.mono fun x hx => ?_⟩) h
    rw [pow_mul, μ1, one_pow, one_smul, weightedPullback, (hm x hx).1, (hm x hx).2, lifted_action_eq K hcLe2 hβ hx, EntrywiseAnalyticAt.certificateBoxes]

theorem unique_up_to_congruence (hProjLaws : CompactProjectionLaws) (intervalProjection2 : LocalImmersionStatement) : PolyGrowthCongruentIsUnipotent := fun D K k r θ B e c d θ' hEmbedding6 hRowCurrent hσ hy hRowNext => by
  obtain ⟨⟨β, h, b⟩, a⟩ := congruent_data_compare K cn idealUnit hcLe2 hBlockEnd hProjLaws intervalProjection2 B hEmbedding6 hRowCurrent hσ hy hRowNext
  obtain ⟨a1, a2, a3⟩ := a β h b
  exact ⟨a1, β, h, b, a2, fun j f f' => ⟨a3 j f f', fun i => (j_left_iff_eventuallyEq K hBlockEnd (((congruent_data_compare K cn idealUnit hcLe2 hBlockEnd hProjLaws intervalProjection2 B hEmbedding6 hRowNext hσ.symm hy.symm hRowCurrent).2
    β⁻¹ (inv_mem h) (by rw [b, arithmeticAction_inv_apply])).2.2 j _ _ i)).2 (eventually_mem_nhdsWithin.mono fun x hx => certificateBoxes_inv_cancel cn h hx)⟩⟩

end PureShimura2.scaleFactor5.Ab
