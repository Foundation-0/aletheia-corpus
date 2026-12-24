/- Reading edition
Derives uniform local control of chart inverses and nonnegativity of the twisted Killing
quadratic form, then assembles eventual geometric bounds.
-/

import P.SpecialPoints.T.ThetaChartSetupCriteria
import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.PureShimura.P.PeriodDomainEquivalence
import P.PureShimura.S.Sl2FrameCoordinatesAndEigenvalues

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaChartSetup.EventualChartEstimates
open Matrix PureShimura2 HeightSizeComparisons Filter Metric FunctionalTranscendence.BoundedDomainChart

theorem nz (x : ℤ) : ∀ᶠ b : ℕ in atTop, x ≤ b := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
theorem hProd5 (x : ℝ) : ∀ᶠ b : ℕ in atTop, x ≤ b := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
theorem ev {n : ℕ} (C : ℝ) (e : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ y : Vec2 n ℝ, C * (1 + ‖y‖) ^ e ≤ ValuationMatrixBounds.bracket2 b y := by
  filter_upwards [eventually_ge_atTop (e + 1), hProd5 C] with b l k y
  refine le_trans ?_ (ValuationMatrixBounds.pow_le_growth2 l)
  rw [mul_pow]
  exact mul_le_mul (k.trans (le_self_pow₀ (Nat.one_le_cast.2 (by omega)) e.succ_ne_zero))
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg y)) e.le_succ) (by positivity) (by positivity)
theorem le_one_of_le_mul_add_self {T j y w : ℝ} (ten_pow_eight_le_T : 0 ≤ T) (hJCastNonneg : 0 ≤ j) (hyPos : 0 ≤ y) (w0 : 0 ≤ w) (h : w ≤ T * (j + y + w))
    (l : 2 * T * ((1 + j) * (1 + y)) ≤ 1) : w ≤ 1 := by
  have a := mul_nonneg ten_pow_eight_le_T hJCastNonneg
  have b := mul_nonneg ten_pow_eight_le_T hyPos
  have c := mul_nonneg a hyPos
  linarith [mul_le_mul_of_nonneg_right (show 2 * T ≤ 1 by linarith) w0]

section
variable {n : ℕ} {L : LieLattice2 n} {J : Vec2 n ℝ} (hIndexJ : J ∈ periodPoints2 L)
include hIndexJ
theorem exists_resolvent_bound : ∃ C : ℝ, 0 < C ∧ ∀ (b : Vec2 n ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 → (1 + ε) • b ∈ Lie.boundedDomain L J →
    ∀ y, ε * ‖y‖ ≤ C * ‖y - ad L ℝ b *ᵥ y‖ := by
  obtain ⟨s, s0, hs⟩ := exists_pos_quadratic_lower hIndexJ.2
  obtain ⟨B, hBPos, hB⟩ := exists_biadditive_polarization (pairing2 L J)
  refine ⟨2 * B / s, by positivity, fun b ε e0 e1 h y => ?_⟩
  have hBound := gram_ad_le_self hIndexJ h y
  have hGramNonneg : 0 ≤ pairing2 L J (y - (1 + ε) • ad L ℝ b *ᵥ y) (y - (1 + ε) • ad L ℝ b *ᵥ y) :=
    (gram_eq_dotProduct_mulVec _ _).symm ▸ hIndexJ.2.posSemidef.dotProduct_mulVec_nonneg _
  have hLeAbs := (le_abs_self _).trans (hB y (y - ad L ℝ b *ᵥ y))
  have hCoercive : s * ‖y‖ ^ 2 ≤ pairing2 L J y y := (gram_eq_dotProduct_mulVec y y).symm ▸ hs y
  simp only [FunctionalTranscendence.BoundedDomainChart.ad_smul, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    gram_symm hIndexJ (ad L ℝ b *ᵥ y) y] at hBound hGramNonneg hLeAbs
  rw [div_mul_eq_mul_div, le_div_iff₀ s0]
  rcases (norm_nonneg y).eq_or_lt with z | z
  · rw [← z, mul_zero, zero_mul]; positivity
  refine le_of_mul_le_mul_left ?_ z
  have p : 0 ≤ B * ‖y‖ * ‖y - ad L ℝ b *ᵥ y‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hLeAbs (by linarith : 0 ≤ 1 + ε), mul_le_mul_of_nonneg_left hCoercive e0.le,
    mul_le_mul_of_nonneg_left e1 p]
theorem exists_lipschitz_constrainedValue : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Lie.boundedDomain L J, ∀ b' ∈ Lie.boundedDomain L J, C * (1 + ‖Lie.constrainedValue L J b‖) ^ 2 * ‖b' - b‖ ≤ 1 →
    ‖Lie.constrainedValue L J b' - Lie.constrainedValue L J b‖ ≤ 1 := by
  obtain ⟨a, a0, h⟩ := down2 hIndexJ PureShimura2.L.analytic_frame_coordinates_exist
  obtain ⟨C, C0, k⟩ := exists_resolvent_bound hIndexJ
  obtain ⟨A, hAPos, hA⟩ := exists_ad_mulVec_bound L
  obtain ⟨δ, d0, d1, hDeltaLeA⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ a := ⟨min 1 a, by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨2 * (C * A * (1 + ‖J‖)) / δ, by positivity, fun b m b' m' l => ?_⟩
  have e := squareInterp m
  have e' := squareInterp m'
  have h := h b m
  generalize Lie.constrainedValue L J b = y at *
  generalize Lie.constrainedValue L J b' = y' at *
  have n0 := norm_nonneg y
  have k := k b (δ / (1 + ‖y‖)) (by positivity) ((div_le_self d0.le (by linarith)).trans d1) (h _ (by positivity) (by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hDeltaLeA n0])) (y' - y)
  have q : y' - y - ad L ℝ b *ᵥ (y' - y) = ad L ℝ (b' - b) *ᵥ (J + y + (y' - y)) := by
    rw [show ad L ℝ (b' - b) = ad L ℝ b' - ad L ℝ b from map_sub (HermitianTransfer.B.adLinear L ℝ) b' b]
    simp only [sub_mulVec, mulVec_add, mulVec_sub]
    linear_combination e' - e
  rw [q, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← le_div_iff₀' d0] at k
  refine le_one_of_le_mul_add_self (T := C * A * ‖b' - b‖ * (1 + ‖y‖) / δ) (by positivity) (norm_nonneg J) n0 (norm_nonneg _) (k.trans ?_)
    (le_of_eq_of_le (by ring) l)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hA _ _).trans
    (mul_le_mul_of_nonneg_left norm_add₃_le (by positivity))) C0.le) (by positivity)) d0.le).trans_eq (by ring)
end

theorem shiftedVertexProduct {D : Datum2} (c : FunctionalTranscendence.ThetaCoordinateChange D) : ∀ᶠ b : ℕ in atTop, ∀ y ∈ D.X, ‖c.cd y‖ ≤ b ∧
    ∀ v ∈ closedBall (c.cd y) (scale2 b ‖y‖)⁻¹, v ∈ c.Ω ∧ ‖c.pt v - y‖ ≤ 1 := by
  obtain ⟨δ, d0, -, hδ⟩ := radius2 c L.cayley_param_bijection L.lie_domain_chart_structure L.analytic_frame_coordinates_exist
  obtain ⟨C, C0, hC⟩ := exists_lipschitz_constrainedValue D.mem
  obtain ⟨R, hR⟩ := c.op.2.2.1.exists_norm_le
  obtain ⟨E, -, hE⟩ := (LinearMap.toContinuousLinearMap (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.realPartLm D.n ∘ₗ c.B.mulVecLin.restrictScalars ℝ)).bound
  filter_upwards [ev (n := D.n) (2 / δ) 1, ev (n := D.n) (C * E) 2, hProd5 R] with b h1 h2 h3 y m
  obtain ⟨m1, hmEq, -⟩ := c.bij.2 y m
  refine ⟨(hR _ m1).trans h3, fun v k => ?_⟩
  have r : ValuationMatrixBounds.bracket2 b y * ‖v - c.cd y‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 k) ValuationMatrixBounds.growth_pos.le).trans_eq (mul_inv_cancel₀ ValuationMatrixBounds.growth_pos.ne')
  have o : v ∈ c.Ω := hδ _ m1 (by
    have := (mul_le_mul_of_nonneg_right (h1 y) (norm_nonneg _)).trans r
    rw [pow_one, mul_assoc, div_mul_eq_mul_div, div_le_one d0] at this
    rw [mem_ball_iff_norm, hmEq, lt_div_iff₀ (by positivity)]
    linarith)
  have u := logDeriv2 c L.cayley_param_bijection L.lie_domain_chart_structure m1
  have u' := logDeriv2 c L.cayley_param_bijection L.lie_domain_chart_structure o
  have := hC _ u.1 _ u'.1
  rw [← u.2, ← u'.2, hmEq, ← map_sub, ← mulVec_sub] at this
  exact ⟨o, this ((mul_le_mul_of_nonneg_left (hE (v - c.cd y)) (by positivity)).trans (le_of_eq_of_le (by ring)
    ((mul_le_mul_of_nonneg_right (h2 y) (norm_nonneg _)).trans r)))⟩
theorem hnNonneg {D : Datum2} {y : Vec2 D.n ℝ} (h : y ∈ D.X) (e : Vec2 D.n ℂ) : 0 ≤ supportFiltration D y e :=
  have q : ∀ x, 0 ≤ x ⬝ᵥ D.twistedKillingForm y *ᵥ x := (EntrywiseAnalyticAt.P.point2 h).2.posSemidef.dotProduct_mulVec_nonneg
  (add_nonneg (q fun i => (e i).re) (q fun i => (e i).im)).trans_eq (by
    simp [supportFiltration, dotProduct, mulVec, Finset.mul_sum, Finset.sum_add_distrib])

theorem eventual_domain_and_chart_bounds (c2 : scaleFactor5.LocalChartsExist) (tr : ProjectedTransportBound) (hFinMod : ExistsCommutingIdempotentInverse) : EventualDomainAndChartBounds := fun D => by
  obtain ⟨K⟩ := c2 D
  obtain ⟨c, h⟩ := FinitenessEstimates.encodedChartWitness.comparisonBound_scale D
  obtain ⟨e, Ψ, e1, e2, hEmbed, hPsiSpec⟩ := hFinMod D
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop 65536, eventually_ge_atTop D.n, eventually_ge_atTop c, hProd5 ‖D.y₀‖, shiftedVertexProduct K.toThetaCoordinateChange,
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k => nz |D.L.c i j k|,
    eventually_all.2 fun i => eventually_all.2 fun p => (hProd5 ‖K.A p i‖).and (hProd5 ‖K.B i p‖),
    eventually_all.2 fun i => eventually_all.2 fun j => (hProd5 ‖e i j‖).and (hProd5 ‖Ψ i j‖)] with b l1 routing_lower_bound exists_singleton_norm_lower_bound locUnif overflow_le_bucket_capacity hStabFinite hEventBound hGaloisTwist2
  refine ⟨⟨⟨l1, routing_lower_bound, hStabFinite⟩, fun β z ρ m a t u => FinitenessEstimates.encodedChartWitness.eqv_of_le (m (mem_ball_self (pos_of_mem_ball u))) (m u) (pow_le_pow_right₀
    ((one_le_div (sub_pos.2 (mem_ball_iff_norm.1 u))).2 (sub_le_self _ (norm_nonneg _))) exists_singleton_norm_lower_bound) (h β z ρ m a t u), fun y m y₁ m₁ v =>
      (tr D y m y₁ m₁ v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast l1) (hnNonneg m _))⟩, ⟨locUnif, hEventBound⟩, overflow_le_bucket_capacity, e, Ψ, e1, e2, hEmbed, hPsiSpec, hGaloisTwist2⟩

end PureShimuraBounds2.ThetaChartSetup.EventualChartEstimates
