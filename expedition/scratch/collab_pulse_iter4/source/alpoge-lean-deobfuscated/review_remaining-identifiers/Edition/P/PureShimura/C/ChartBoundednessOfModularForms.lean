/- Reading edition
Bounds forms of fixed weight and level on reduction charts and builds a Wronskian-type
determinant from derivatives. The determinant is again a form of raised weight and
satisfies the same boundedness property.
-/

import P.PureShimura.C.ChartWronskianDeterminants
import P.PureShimura.U.UpperHalfPlaneBoundsForForms
import P.PureShimura.M.ModelChartBridgeFromLie
import P.PureShimura.P.PeakingSeriesAndChartCoverHypotheses

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.H
open Matrix Complex Filter Topology
open W (norm2 realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix ProjectiveThetaImageInvariance hasFamilySizeWithAdvice Control BoundedEquationFamily)
open N (isAutomorphismMatrix movesTo)
open N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates analyticAtSubalgebra vector_mem_analyticAt_iff)
open EntrywiseAnalyticAt.Y (chosenPoint movesTo_movedPoint sigma_equivariant chosenPoint_eq rational_action_mul isAutomorphism_e2_shift blockMinGram_mul_norm_sq_eq e2_zero3 matrixPointMap_mem_subalgebra eq_mulVec_of_movesTo_real analyticAt_comp_holomorphic indicatorWeight)
open EntrywiseAnalyticAt.P (finite_coord_valuations_below_one integral_automorph_props base_point_mem_domain)
open U
open scoped N.NilpotentOrbitDegeneration
open Metric
open EntrywiseAnalyticAt (ActiveKeysBounded)
open EntrywiseAnalyticAt.P (relMatrix arithmeticAction_mem_of_terms)
open FunctionalTranscendence (ThetaCoordinateChange)
open W (directionalDeriv domainComplexDimension)
variable {D : Datum2} {M k w : ℕ} {f g : Vec2 D.n ℝ → ℂ} {y : Vec2 D.n ℝ}

theorem exp_mul_poly_bounded {δ : ℝ} (h : 0 < δ) (m : ℕ) : ∃ C, ∀ σ : ℝ, 0 ≤ σ → Real.exp (-(δ * σ)) * (1 + σ) ^ m ≤ C :=
  ⟨m.factorial * Real.exp δ / δ ^ m, fun σ z => by
    have := (div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp (δ * (1 + σ)) (by positivity) m)
    rw [le_div_iff₀ (by positivity), Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (by positivity), ← mul_pow, mul_left_comm,
      ← Real.exp_add, mul_comm (1 + σ), show δ * σ + δ = δ * (1 + σ) by ring]
    exact this⟩
theorem form_bounded_on_chart (M0 : 0 < M) (h : D.IsAutomorphicForm M k f) (u : BoundedEquationFamily D k f) (a : D.NilpotentConeData) : ∃ C : ℝ, ∀ y ∈ a.set, ‖f y‖ ≤ C := by
  obtain ⟨η, hEtaPos, O, hOOpen, o', -, H⟩ := guardedPhi D M a a.K M0 a.hCompact2.1 a.hCompact2.2
  obtain ⟨Θ, a1, a2, a3⟩ := H k f h
  obtain ⟨witness, hWitnessCond, hWitnessProp⟩ := EntrywiseAnalyticAt.Y.exists_coord_prod_factor_of_vanishing (isOpen_ball.prod hOOpen) a1 (fun p m j e => a3 u p m ⟨j, e⟩) Finset.univ
  have δ0 : 0 < Real.pi / M := by positivity
  have hProdSubset := Set.prod_mono (closedBall_subset_ball (x := (0 : Fin a.m → ℂ))
    (Real.one_lt_exp_iff.2 (show 0 < Real.pi * η / M by positivity))) o'
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ 1).prod (a.hCompact2.1.image_of_continuousOn (((selectCoordinateBlock D).1 _ base_point_mem_domain).1.mono a.hCompact2.2))
    ).exists_bound_of_continuousOn (hWitnessCond.continuousOn.mono hProdSubset)
  obtain ⟨B, b, hb, hB⟩ := EntrywiseAnalyticAt.Y.exists_polynomial_bound_e2 a dist_sq_le_of_segment
  obtain ⟨E, hE⟩ := exp_mul_poly_bounded δ0 (b * k)
  refine ⟨|C| * B ^ k * E, fun y ⟨t, t0, x, hx, tr⟩ => ?_⟩
  have q : ∀ j, ‖Siegel2.ex (I * t j / (2 * M))‖ = Real.exp (-(Real.pi / M * t j)) := fun j => by rw [EntrywiseAnalyticAt.Y.norm_ex_div_two_mul M0, I_mul_im, ofReal_re]
  have m : ((fun j => Siegel2.ex (I * t j / (2 * M))), D.co D.y₀ x) ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K) :=
    ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (q j).trans_le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg δ0.le (t0 j))))), x, hx, rfl⟩
  have s0 : 0 ≤ ∑ j, t j := Finset.sum_nonneg fun j _ => t0 j
  have n : ‖fun j => I * t j‖ ≤ ∑ j, t j := (pi_norm_le_iff_of_nonneg s0).2 fun j => by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (t0 j)]
    exact Finset.single_le_sum (fun j _ => t0 j) (Finset.mem_univ j)
  have hBoundLe6 := (hB _ x (a.hCompact2.2 hx)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_right n 1) b) hb)
  rw [← a2 x (a.hCompact2.2 hx) (o' ⟨x, hx, rfl⟩) _ _ (fun j => by rw [I_mul_im, ofReal_re]; linarith [t0 j]) tr, hWitnessProp _ (hProdSubset m), norm_mul,
    norm_mul, norm_pow, norm_prod]
  simp only [q]
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ((hC _ m).trans (le_abs_self C)) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) hBoundLe6 k) (by positivity) (by positivity)).trans (le_of_eq_of_le ?_
      (mul_le_mul_of_nonneg_left (hE _ s0) (by positivity)))
  rw [mul_pow, ← pow_mul]
  ring
theorem bounded_norm_of_chart_cover (intCast_mulVec_eq : EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.FiniteMonomialChartCover) (M0 : 0 < M) (d : 3 ∣ M) (h : D.IsAutomorphicForm M k f) (u : BoundedEquationFamily D k f) : Control D k f := by
  obtain ⟨𝒞, f1, f2, -⟩ := intCast_mulVec_eq D M M0 d
  choose C hC using form_bounded_on_chart M0 h u
  obtain ⟨C', hC'⟩ := (f1.image C).bddAbove
  refine ⟨C' ^ 2, fun y m => ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m
  rw [← normFromZero_sq, ← norm_invariant_congruence_action h i m]
  exact pow_le_pow_left₀ weightedNorm_nonneg2 ((normFromZero_le_norm (arithmeticAction_mem_of_terms (isAut_of_mem_congruence i) m)).trans ((hC a _ q).trans (hC' ⟨a, ha, rfl⟩))) 2
theorem derivation_mulVec_eq_fderiv (c : ThetaCoordinateChange D) (h : D.IsHolomorphicAtIdentity f) (hy : y ∈ D.X) (v : Fin c.N → ℂ) :
    directionalDeriv D (c.B *ᵥ v) f y = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) v := by
  obtain ⟨m, -, e⟩ := c.bij.2 y hy
  rw [← (differentiableAt_chart_comp c h m).lineDeriv_eq_fderiv]
  refine EventuallyEq.deriv_eq (((Continuous.tendsto' (f := fun s : ℂ => c.cd y + s • v) (by fun_prop) 0 _ (by simp)).eventually
    (c.op.1.eventually_mem m)).mono fun s q => congrArg f ?_)
  rw [← e, ← mulVec_smul, ← mulVec_add, ← FunctionalTranscendence.BoundedDomainChart.coord_pt_eq_mulVec c q]
  exact Set.InjOn.leftInvOn_invFunOn (fun a p b q r => by
    rw [← (c.bij.2 a p).2.1, c.op.2.2.2.1 ((c.bij.2 a p).2.2.trans (r.trans (c.bij.2 b q).2.2.symm)), (c.bij.2 b q).2.1])
      (c.bij.1 _ q).1
theorem wronskian_form_and_bounded (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (intCast_mulVec_eq : EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.FiniteMonomialChartCover) (c : ThetaCoordinateChange D) (M0 : 0 < M) (d : 3 ∣ M) {N : ℕ} (e : N = c.N) {β : Fin N → Vec2 D.n ℂ}
    (hβ : ∀ i, D.pm D.y₀ *ᵥ β i = β i) {s : Fin (N + 1) → Vec2 D.n ℝ → ℂ} (h : ∀ i, D.IsAutomorphicForm M k (s i))
    (hg : ∀ y, g y = (of fun j => (Fin.cons (s j y) fun i => directionalDeriv D (β i) (s j) y : Fin (N + 1) → ℂ)).det) :
    D.IsAutomorphicForm M (k * (N + 1) + 1) g ∧ Control D (k * (N + 1) + 1) g := by
  subst e
  choose v hWitness using fun i => FunctionalTranscendence.WronskianJacobian.span_bounded_elements_eq_top c scaling_zero_iff_components lie_property (β i)
  have F : D.IsAutomorphicForm M ((c.N + 1) * k + 1) (wronskianDet2 c s) := FunctionalTranscendence.WronskianJacobian.bounded_wronskian_power_expansion scaling_zero_iff_components lie_property hFinMod D c M k s h
  obtain ⟨C, b⟩ := bounded_norm_of_chart_cover intCast_mulVec_eq M0 d F (wronskian_bounded_equation c M0 h)
  have e : ∀ y ∈ D.X, g y = wronskianDet2 c s y * (of v)ᵀ.det := fun y m => by
    rw [hg, wronskianDet2, FunctionalTranscendence.WronskianJacobian.det_localMatrix_scale (s := 1) (μ := 0) (x := fun i => s i y) (l := fun i => (fderiv ℂ (fun v => s i (c.pt v)) (c.cd y)).comp
      (LinearMap.toContinuousLinearMap (of v)ᵀ.mulVecLin)) (fun i => (one_mul _).symm) fun i u => by
        rw [one_mul, Pi.zero_apply, mul_zero, add_zero]; rfl, one_pow, one_mul]
    refine congrArg det (congrArg of (funext fun j => congrArg _ (funext fun i => ?_)))
    rw [← hβ, ← hWitness, derivation_mulVec_eq_fderiv c (h j).1.1 m]
    exact congrArg _ (mulVec_single_one (of v)ᵀ i).symm
  rw [mul_comm k]
  exact ⟨⟨EntrywiseAnalyticAt.P.mem_polynomialGrowth_of_eqOn (f := (of v)ᵀ.det • wronskianDet2 c s) ((relMatrix D).smul_mem F.1 _) fun y m => (e y m).trans (mul_comm _ _),
    fun γ i y m => by rw [e _ (arithmeticAction_mem_of_terms (isAut_of_mem_congruence i) m), e y m, F.2 γ i y m, mul_assoc]⟩, C * ‖(of v)ᵀ.det‖ ^ 2, fun y m => by
      rw [e y m, norm_mul, mul_pow, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (b y m) (sq_nonneg _)⟩
theorem exists_norm_bound_of_gram_bound (nm : NumericalBounds) (a : D.NilpotentConeData) (S : ℝ) : ∃ R, ∀ t : Vec2 a.m ℝ, (∀ j, 0 ≤ t j) → ∀ x ∈ a.K, ∀ y, movesTo D (G a t I) x y →
    blockMinGram D y * ‖D.idx5 (G a t I) x‖ ^ 2 ≤ S → ‖y‖ ≤ R := by
  obtain ⟨c, c0, nm⟩ := nm D.n
  obtain ⟨C, e, b, -⟩ := (dist_sq_le_of_segment D).2.2.2.2
  obtain ⟨R, hR⟩ := a.hCompact2.1.isBounded.exists_norm_le
  obtain ⟨μ, hMuCond, hμ⟩ := N.MatrixExponential.twistedKillingForm D a.K a.hCompact2.2 a.hCompact2.1
  refine ⟨R + √(|C| * (1 + R) ^ e * S * c / μ), fun t t0 x m y tr s => ?_⟩
  have hx := a.hCompact2.2 m
  have r := hR x m
  have hRhsNonneg := (norm_nonneg x).trans r
  obtain ⟨n1, hBoundLe6, -⟩ := nm D le_rfl y tr.1 x hx
  have hK6 : 1 ≤ |C| * (1 + R) ^ e * blockMinGram D x := (b x hx).2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (by positivity) (by linarith) e) (by positivity) (abs_nonneg C)) (blockMinGram_pos hx).le)
  have k1_2 := norm_monotone_imaginary hx (exists_related_point hx t0) (t := 2 * I.im) zero_le_one (by simp)
  have k2 := gram_mul_norm_sq_eq hx tr
  rw [ofReal_one, mul_one] at k1_2
  rw [finiteness_branch_of_auxiliary_results hx tr] at s
  have p0 := (norm_pos_iff.2 (flowFactor_ne_zero hx tr)).trans_le k1_2
  have hLower8 : blockMinGram D x ≤ S * rho2 D y x := (le_of_mul_le_mul_right (k2.ge.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) k1_2 2) n1.le).trans_eq (by ring))) p0).trans (mul_le_mul_of_nonneg_right s n1.le)
  have d := hμ x m (y - x)
  have c1 : (0 : ℝ) < c := by positivity
  have d0 : 0 ≤ domainSeparation D x y / c := div_nonneg (le_trans (by positivity) d) c1.le
  have hTNonneg : 0 ≤ |C| * (1 + R) ^ e := by positivity
  generalize |C| * (1 + R) ^ e = T at hK6 hTNonneg
  have hDivLeTS : domainSeparation D x y / c ≤ T * S := by
    linarith [mul_le_mul_of_nonneg_right (hK6.trans (mul_le_mul_of_nonneg_left hLower8 hTNonneg)) (add_nonneg zero_le_one d0),
      mul_le_mul_of_nonneg_left hBoundLe6 (mul_nonneg hTNonneg (p0.le.trans s))]
  linarith [Real.le_sqrt_of_sq_le ((le_div_iff₀' hMuCond).2 (d.trans ((div_le_iff₀ c1).1 hDivLeTS))), norm_sub_norm_le y x]
theorem small_norm_forces_bounded_point (nm : NumericalBounds) {a : D.NilpotentConeData} (p : w * k ≠ 0) (l : ActiveKeysBounded a k f) {C' : ℝ} (h : ∀ y ∈ D.X, ‖f y ^ w‖ ≤ C' * ‖g y‖ ^ k) (C : ℝ) :
    ∃ R, ∀ y ∈ a.set, norm2 D w g y < C → ‖y‖ ≤ R := by
  obtain ⟨ε, ε0, l⟩ := l
  obtain ⟨R, r⟩ := exists_norm_bound_of_gram_bound nm a (1 + (C' * C ^ k) ^ 2 / (ε ^ w) ^ 2)
  refine ⟨R, fun y ⟨t, t0, x, m, tr⟩ s => r t t0 x m y tr ?_⟩
  have k1_2 := pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity)
    (l x m _ y (fun j => by simpa using t0 j) tr) w).trans ((norm_pow _ _).ge.trans (h y tr.1))) 2
  have k2 := pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ weightedNorm_nonneg2 s.le 2) k
  have hTrLe := (blockMinGram_pos tr.1).le
  rw [normFromZero_sq] at k2
  change blockMinGram D y * ‖D.idx5 (D.e2 (a.coordVal fun j => I * t j)) x‖ ^ 2 ≤ _
  generalize ‖D.idx5 (D.e2 (a.coordVal fun j => I * t j)) x‖ = J at k1_2
  have hLower8 : (blockMinGram D y * J ^ 2) ^ (w * k) ≤ (C' * C ^ k) ^ 2 / (ε ^ w) ^ 2 := (le_div_iff₀ (by positivity)).2
    (le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_right k1_2 (pow_nonneg hTrLe (w * k))).trans
      (le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left k2 (sq_nonneg C')).trans_eq (by ring)))))
  exact (le_total _ 1).elim (fun q => q.trans (le_add_of_nonneg_right (by positivity))) fun q =>
    ((le_self_pow₀ q p).trans hLower8).trans (le_add_of_nonneg_left zero_le_one)

theorem boundedCoannihilator (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (intCast_mulVec_eq : EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.FiniteMonomialChartCover) (nm : NumericalBounds) : QuotientGrowthBound := fun D M w r z β J M0 d hz hβ => by
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  refine and_assoc.1 ⟨wronskian_form_and_bounded hFinMod intCast_mulVec_eq c M0 d (ModelValuationsAndHeights.ModelChartBridge.chart_dim_eq_coordinate_count scaling_zero_iff_components lie_property c) hβ.2 (fun j => hz (J j)) fun _ => rfl, fun C hC2 h => ?_⟩
  obtain ⟨𝒞, f1, f2, hMainProp⟩ := intCast_mulVec_eq D M M0 d
  have n : ∀ y, ‖(‖z y‖ : ℂ)‖ = ‖z y‖ := fun y => by rw [norm_real, norm_norm]
  have : ∀ a ∈ 𝒞, ∃ R, ∀ y ∈ a.set, norm2 D w (fun y => ‖z y‖) y < C → ‖y‖ ≤ R := fun a m => by
    obtain ⟨k, f, hK6, hf, l⟩ := hMainProp a m
    obtain ⟨C', b⟩ := h k (f ^ w) ⟨(relMatrix D).pow_mem hf.1 w, fun γ i y m => by
      rw [Pi.pow_apply, Pi.pow_apply, hf.2 γ i y m, mul_pow, ← pow_mul, mul_comm k]⟩
    exact small_norm_forces_bounded_point nm (mul_pos hC2 hK6).ne' l (C' := C') (fun y m => by rw [n]; exact b y m) C
  choose! R hR using this
  obtain ⟨R', hR'⟩ := (f1.image R).bddAbove
  refine ⟨D.X ∩ closedBall 0 R', Set.inter_subset_left, (isCompact_closedBall _ _).inter_left (scaling_zero_iff_components _ D.L _ D.mem).2.2.2.1,
    fun y m => not_lt.1 fun s => m.2 ?_⟩
  obtain ⟨γ, i, a, ha, q⟩ := f2 y m.1
  refine ⟨γ⁻¹, inv_mem i, act2 γ y, ⟨arithmeticAction_mem_of_terms (isAut_of_mem_congruence i) m.1, mem_closedBall_zero_iff.2 ((hR a ha _ q ?_).trans (hR' ⟨a, ha, rfl⟩))⟩, by
    rw [← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, inv_mul_cancel, EntrywiseAnalyticAt.P.arithmeticAction_one_apply]⟩
  rwa [normFromZero_action_eq (isAut_of_mem_congruence i) m.1 (by
    rw [n, n, show z (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ w • z y from funext fun l => (hz l).2 γ i y m.1, norm_smul, norm_pow]), norm2, n]

end PureShimura2.SubdataAndModularForms.H
