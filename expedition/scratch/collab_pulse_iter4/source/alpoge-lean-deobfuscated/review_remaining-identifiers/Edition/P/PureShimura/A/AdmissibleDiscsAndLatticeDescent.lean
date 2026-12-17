/- Reading edition
Shows the Cartan-type involution squares to the identity and anticommutes with adjoint
actions, proves lattice spans are preserved by adjoint maps, and combines chart bounds to
establish admissibility along analytic discs.
-/

import P.PureShimura.B.BoundedDomainChartGrowth

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FunctionalTranscendence.AdmissibleDiscs
open Matrix Complex Filter Topology Metric HermitianTransfer.B PureShimura2.FunctionalTranscendence.HasBoundedAnnihilatingPolynomial PureShimura2.FunctionalTranscendence.UpperHalfPlaneGrowth PureShimura2.FunctionalTranscendence.MatrixAnalyticity PureShimura2.FunctionalTranscendence.BoundedDomainChart Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization

variable {n : ℕ} {L : LieLattice2 n}

lemma involution_mul_ad_eq_neg_ad {y : Vec2 n ℝ} (h : y ∈ periodPoints2 L) : (1 + (2 : ℝ) • ad L ℝ y ^ 2) * ad L ℝ y = -ad L ℝ y := by
  rw [add_mul, one_mul, Matrix.smul_mul, ← pow_succ, h.1]
  module
lemma involution_mul_self2 {y : Vec2 n ℝ} (h : y ∈ periodPoints2 L) : (1 + (2 : ℝ) • ad L ℝ y ^ 2) * (1 + (2 : ℝ) • ad L ℝ y ^ 2) = 1 := by
  have e : (1 + (2 : ℝ) • ad L ℝ y ^ 2) * ad L ℝ y ^ 2 = -ad L ℝ y ^ 2 :=
    (congrArg _ (pow_two _)).trans (by rw [← mul_assoc, involution_mul_ad_eq_neg_ad h, neg_mul, pow_two])
  rw [mul_add, mul_one, Matrix.mul_smul, e, smul_neg, add_neg_cancel_right]

lemma exists_abs_entry_le_one_add_norm_sq (L : LieLattice2 n) (P Q : SquareMatrix n ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec2 n ℝ) (i j : Fin n),
    |(P * (1 + (2 : ℝ) • ad L ℝ y ^ 2) * Q : SquareMatrix n ℝ) i j| ≤ C * (1 + ‖y‖ ^ 2) := by
  obtain ⟨C, C0, h⟩ := exists_biadditive_polarization (W := Fin n → Fin n → ℝ) (((LinearMap.mul ℝ (SquareMatrix n ℝ)).compl₁₂
    (LinearMap.mulLeft ℝ P ∘ₗ adLinear L ℝ) (LinearMap.mulRight ℝ Q ∘ₗ adLinear L ℝ)).compr₂ (ofLinearEquiv ℝ).symm.toLinearMap)
  have en : ∀ (M : SquareMatrix n ℝ) i j, |M i j| ≤ ‖of.symm M‖ := fun M i j =>
    (norm_le_pi_norm (of.symm M i) j).trans (norm_le_pi_norm (of.symm M) i)
  refine ⟨‖of.symm (P * Q)‖ + 2 * C, by positivity, fun y i j => ?_⟩
  have a := (en (P * ad L ℝ y * (ad L ℝ y * Q)) i j).trans (h y y)
  have b := en (P * Q) i j
  rw [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, pow_two, ← mul_assoc, mul_assoc _ _ Q,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  nlinarith [mul_nonneg (norm_nonneg (of.symm (P * Q))) (sq_nonneg ‖y‖)]

theorem reduction_main2 (u1 : hNeg) : ChartVariationFromInputs := by
  intro hSetup D c M a ρ hWeightCtrl hAdmissible h₁ h₂ hInterp
  have hAnalytic : ∀ v ∈ c.Ω, AnalyticMatrixAt ℝ (fun v => ad D.L ℝ (c.pt v)) v := fun v h => .ad D.L (c.hAnalytic2.1 v h)
  have dl : ∀ (Λ : Vec2 D.n ℝ →ₗ[ℝ] SquareMatrix D.n ℝ), ∀ v ∈ c.Ω, ∀ w,
      hNoPrimeFactor ℝ (fun v => Λ (c.pt v)) v w = Λ (fderiv ℝ c.pt v w) := fun Λ v h w => Matrix.ext fun i j =>
    congrArg (· w) ((LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ Λ)).hasFDerivAt.comp v
      (c.hAnalytic2.1 v h).differentiableAt.hasFDerivAt).fderiv
  refine ⟨⟨ρ, fun v => (2 : ℝ) • ad D.L ℝ (c.pt v), fun v => D.twistedKillingForm (c.pt v), ⟨fun i j v h => (hAnalytic v h).smul 2 i j,
    fun i j v h => ((AnalyticMatrixAt.const _).mul ((AnalyticMatrixAt.const 1).add ((hAnalytic v h).exists_lattice_matrix_factorization.smul 2))).neg2 i j⟩,
    fun v h => ⟨(mem_periodPoints_of_mem_domain (c.bij.1 v h).1).2, fun w => ?_⟩, fun γ v h => ?_, fun β hβ m => ?_⟩,
    fun γ => (hInterp.1 γ 0).2, fun _ => rfl⟩
  · have y := mem_periodPoints_of_mem_domain (c.bij.1 v h).1
    have p : fderiv ℝ c.pt v w ∈ Lie.pp D.L (c.pt v) := mem_pp_iff2.2 (by
      have := c.cr v h (I • w)
      rwa [c.cr v h w, mulVec_neg, neg_neg, smul_smul, I_mul_I, neg_one_smul, map_neg, eq_comm] at this)
    have e1 := ((u1 ℝ _ c.Ω).1 _ _ _ (fun v => ((-2 : ℝ) • killingMatrix2 D.L ℝ) * ad D.L ℝ (c.pt v)) (fun v => ad D.L ℝ (c.pt v))
      (fun i j v h => (AnalyticMatrixAt.const _).mul (hAnalytic v h) i j) fun i j v h => hAnalytic v h i j).2 v h w
    rw [show hNoPrimeFactor ℝ (fun v => ad D.L ℝ (c.pt v)) v w = ad D.L ℝ _ from dl (adLinear D.L ℝ) v h w,
      show hNoPrimeFactor ℝ (fun v => ((-2 : ℝ) • killingMatrix2 D.L ℝ) * ad D.L ℝ (c.pt v)) v w = ((-2 : ℝ) • killingMatrix2 D.L ℝ) * ad D.L ℝ _ from
        dl (LinearMap.mulLeft ℝ _ ∘ₗ adLinear D.L ℝ) v h w] at e1
    have e2 : hNoPrimeFactor ℝ (fun v => D.twistedKillingForm (c.pt v)) v w =
        hNoPrimeFactor ℝ (fun v => ((-2 : ℝ) • killingMatrix2 D.L ℝ) * ad D.L ℝ (c.pt v) * ad D.L ℝ (c.pt v)) v w := by
      rw [show (fun v => D.twistedKillingForm (c.pt v)) = fun v => -killingMatrix2 D.L ℝ + ((-2 : ℝ) • killingMatrix2 D.L ℝ) * ad D.L ℝ (c.pt v) *
        ad D.L ℝ (c.pt v) from funext fun v => by
          rw [Datum2.twistedKillingForm, mul_add, mul_one, Matrix.mul_smul, pow_two, mul_assoc, Matrix.smul_mul, neg_add, neg_smul]]
      exact Matrix.ext fun i j => DFunLike.congr_fun (fderiv_const_add (𝕜 := ℝ) (x := v) (f := fun v =>
        ((-2 : ℝ) • killingMatrix2 D.L ℝ * ad D.L ℝ (c.pt v) * ad D.L ℝ (c.pt v) : SquareMatrix D.n ℝ) i j) ((-killingMatrix2 D.L ℝ) i j)) w
    have hDerivSmul : hNoPrimeFactor ℝ (fun v => (2 : ℝ) • ad D.L ℝ (c.pt v)) v (I • w) = (2 : ℝ) • adLinear D.L ℝ _ :=
      dl ((2 : ℝ) • adLinear D.L ℝ) v h (I • w)
    refine (e2.trans e1).trans (Eq.trans ?_ (congrArg (D.twistedKillingForm (c.pt v) * ·) hDerivSmul).symm)
    rw [c.cr v h, map_neg, ← ad_eq_ad_linear, ad_bracket_eq_commutator, Datum2.twistedKillingForm, Matrix.mul_smul, neg_mul_neg, mul_assoc (killingMatrix2 D.L ℝ), mul_sub,
      ← mul_assoc _ (ad D.L ℝ (c.pt v)), involution_mul_ad_eq_neg_ad y, ← mul_assoc _ (ad D.L ℝ (fderiv ℝ c.pt v w)), involution_anticommutes_ad y p, neg_mul (_ * _),
      mul_assoc (ad D.L ℝ (fderiv ℝ c.pt v w)), involution_mul_ad_eq_neg_ad y]
    simp only [mul_sub, mul_neg, neg_mul, Matrix.smul_mul, mul_assoc]
    module
  · have g := isAut_of_mem_congruence γ.2
    rw [act_of_mem γ h]
    change (frameZeroSet (ρ γ))ᵀ * D.twistedKillingForm (c.pt (a γ v)) * frameZeroSet (ρ γ) = D.twistedKillingForm (c.pt v)
    rw [(hInterp.1 γ v).1, (hInterp.1 γ v).2, (c.bij.2 _ (arithmeticAction_mem_of_terms g (c.bij.1 v h).1)).2.1]
    change (hgZero2 ℝ γ.1)ᵀ * -(killingMatrix2 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ (hgZero2 ℝ γ.1 *ᵥ c.pt v) ^ 2)) * hgZero2 ℝ γ.1 = _
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (hgZero2 ℝ γ.1), add_mul, Matrix.smul_mul,
      ← (SemiconjBy.pow_right (cast_matrix_intertwines_ad g (c.pt v)) 2).eq, one_mul, mul_add, Matrix.mul_smul, ← mul_assoc, cast_matrix_preserves_killing g, Datum2.twistedKillingForm,
      mul_add, mul_one, Matrix.mul_smul]
  · obtain ⟨C, k, h⟩ := hSetup D (fun u => c.pt (β u)) (fun u hu => (c.bij.1 _ (m hu)).1)
      (AnalyticOnNhd.congr exists_finite_valuation_conditions (fun u hu => (ratio_scalar_descends c.B.mulVecLin _).comp (hβ u hu)) fun u hu => (coord_pt_eq_mulVec c (m hu)).symm)
    obtain ⟨A, hASpec, hA⟩ := exists_abs_entry_le_one_add_norm_sq D.L (-killingMatrix2 D.L ℝ) 1
    obtain ⟨B, hBSpec, hB⟩ := exists_abs_entry_le_one_add_norm_sq D.L (-1) (killingMatrix2 D.L ℝ)⁻¹
    refine ⟨(A + B) * (1 + C ^ 2), k * 2, fun u hu i j => ?_⟩
    have y := mem_periodPoints_of_mem_domain (c.bij.1 _ (m hu)).1
    have b : 1 + ‖c.pt (β u)‖ ^ 2 ≤ (1 + C ^ 2) * ackermannBound2 u ^ (k * 2) := by
      rw [add_mul, one_mul, pow_mul, ← mul_pow]
      exact add_le_add (one_le_pow₀ (one_le_pow₀ (one_le_one_add_norm3 hu))) (pow_le_pow_left₀ (norm_nonneg _) (h u hu) 2)
    change |D.twistedKillingForm (c.pt (β u)) i j| ≤ _ ∧ |(D.twistedKillingForm (c.pt (β u)))⁻¹ i j| ≤ _
    rw [inv_eq_left_inv (B := -1 * (1 + (2 : ℝ) • ad D.L ℝ (c.pt (β u)) ^ 2) * (killingMatrix2 D.L ℝ)⁻¹) (by
      rw [Datum2.twistedKillingForm, neg_one_mul, neg_mul, neg_mul_neg, mul_assoc, nonsing_inv_mul_cancel_left _ _ (killing_det_ne_zero D.mem).isUnit,
        involution_mul_self2 y]), Datum2.twistedKillingForm, ← neg_mul, ← mul_one (-killingMatrix2 D.L ℝ * _), mul_assoc (A + B)]
    exact ⟨(hA _ i j).trans (mul_le_mul (by linarith) b (by positivity) (by positivity)),
      (hB _ i j).trans (mul_le_mul (by linarith) b (by positivity) (by positivity))⟩

variable {D : Datum2} {U : RationalSubspace D.n} {x y : Vec2 D.n ℝ}

lemma commutator_mem_of_invariant (h : ∀ u ∈ U, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat u ∈ project2 U) : ∀ u ∈ project2 U, ad D.L ℝ y *ᵥ u ∈ project2 U := fun _ hu =>
  (Submodule.span_le (p := (project2 U).comap (ad D.L ℝ y).mulVecLin)).2 (by rintro _ ⟨u, hu, rfl⟩; exact h u hu) hu

lemma torsionCompat_of_mem (h : D.TorsionMatrixCompatibility U y) (hx : x ∈ D.subspaceSlice U y) : D.TorsionMatrixCompatibility U x := ⟨hx.1, h.2.1, fun u hu => by
  have : ad D.L ℝ (countable_algebraicClosure_rat u) *ᵥ (x - y) ∈ project2 U := commutator_mem_of_invariant (fun w hw => Submodule.subset_span ⟨_, h.2.1 u hu w hw, funext fun i => by
    simp [countable_algebraicClosure_rat, ad, mulVec, dotProduct, Matrix.sum_apply]⟩) _ hx.2
  rw [mulVec_sub, ad_mul_vec_antisymm _ x, ad_mul_vec_antisymm _ y] at this
  simpa using sub_mem (h.2.2 u hu) this⟩

lemma le_finrank_of_ad_injective (hy : y ∈ D.X) (h : D.TorsionMatrixCompatibility U x) : D.hFinMod U y ≤ D.hFinMod U x := by
  refine Nat.div_le_div_right (LinearMap.finrank_le_finrank_of_injective (f := (ad D.L ℝ x).mulVecLin.restrict
    (p := project2 U ⊓ D.pp y) (q := project2 U ⊓ D.pp x) fun u hu => ⟨commutator_mem_of_invariant h.2.2 u hu.1, u, rfl⟩)
    ((injective_iff_map_eq_zero _).2 fun ⟨u, _, w, e⟩ z => Subtype.ext (by_contra fun (u0 : u ≠ 0) => ?_)))
  have z : ad D.L ℝ x *ᵥ u = 0 := congrArg Subtype.val z
  have a : 0 < u ⬝ᵥ _ *ᵥ u := (mem_periodPoints_of_mem_domain h.1).2.dotProduct_mulVec_pos u0
  have b : 0 < u ⬝ᵥ _ *ᵥ u := (mem_periodPoints_of_mem_domain hy).2.dotProduct_mulVec_pos u0
  have t : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ u = -u := by
    rw [← e, mulVecLin_apply, mulVec_mulVec, involution_mul_ad_eq_neg_ad (mem_periodPoints_of_mem_domain hy), neg_mulVec]
  rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, z, mulVec_zero, smul_zero,
    add_zero, dotProduct_neg] at a
  rw [neg_mulVec, ← mulVec_mulVec, t, mulVec_neg, neg_neg] at b
  linarith

theorem admissibility_along_disc (chartBound_scale : PeriodCoordinateTopology) : AdmissibilityAlongDisc := by
  intro D U y t₀ hT0 h₀ hCond ev
  obtain ⟨c, -⟩ := chartBound_scale D
  obtain ⟨F, -, hF⟩ := left c
  have a1 := (differentiableOn_pi.2 hT0.1).analyticOnNhd isOpen_ball
  have a2 : AnalyticOnNhd ℝ y (ball 0 1) := AnalyticOnNhd.congr isOpen_ball
    (fun t ht => (c.hAnalytic2.1 _ (c.bij.2 _ (hT0.2.1 t ht)).1).comp_of_eq ((ratio_scalar_descends F _).comp (a1 t ht)).restrictScalars
      (hF _ (hT0.2.1 t ht))) fun t ht => (congrArg c.pt (hF _ (hT0.2.1 t ht))).trans (c.bij.2 _ (hT0.2.1 t ht)).2.1
  have w : ∀ t ∈ ball (0 : ℂ) 1, y t - y t₀ ∈ project2 U := fun t ht =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ =>
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun t => φ (y t - y t₀))
        (fun t ht => (ratio_scalar_descends φ _).comp ((a2 t ht).sub analyticAt_const)) (convex_ball _ _).isPreconnected h₀
        (ev.mono fun t ht => (Submodule.mem_dualAnnihilator _).1 hφ _ ht.2) ht
  have z := mem_ball_self (x := (0 : ℂ)) one_pos
  have n0 := torsionCompat_of_mem hCond ⟨hT0.2.1 0 z, w 0 z⟩
  exact ⟨n0, (le_finrank_of_ad_injective n0.1 hCond).antisymm (le_finrank_of_ad_injective hCond.1 n0), fun t ht => ⟨hT0.2.1 t ht, by
    simpa using sub_mem (w t ht) (w 0 z)⟩⟩

end PureShimura2.FunctionalTranscendence.AdmissibleDiscs
