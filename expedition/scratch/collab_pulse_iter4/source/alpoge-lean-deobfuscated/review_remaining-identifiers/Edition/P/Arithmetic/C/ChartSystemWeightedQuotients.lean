/- Reading edition
Develops chart systems built from weighted quotients of bivariate polynomials by
derivative powers. It proves coordinate identities, valuation formulas and
multiplicativity, and that equal quotients mean divisibility by the curve equation.
-/

module
public import P.Arithmetic.W.WeightedChartTransitionEvaluation
public import P.Arithmetic.R.RectangleAtlasAndBranchConditions
public import P.Arithmetic.C.ChartPoleDivisorsAndDerivativeSections
public import P.Arithmetic.U.UniformizersAtSmoothPlanePoints

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [hasGraphSizeBound k K] {σ : RectangleRepresentation} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.coefficientSpace → k[X][Y]}

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem homogeneous_div_scale (d : ℕ) (q : k[X][Y]) (a b c t : K) (ht : t ≠ 0) :
    homogeneousEval4 d q (a / t) (b / t) (c / t) = homogeneousEval4 d q a b c / t ^ d := by
  simp only [homogeneousEval4, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  have e : t ^ d = t ^ i * t ^ j * t ^ (d - i - j) := by
    rw [← pow_add, ← pow_add]
    congr 1
    have := Finset.mem_range.1 hj
    have := Finset.mem_range.1 hi
    omega
  rw [e, div_pow, div_pow, div_pow]
  field_simp

namespace RectangleRepresentation

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem IsPlaneAtlas.to_chart_system (h : σ.IsPlaneAtlas ξ υ G N) : σ.PlaneChartConditions ξ υ G N := by
  refine ⟨fun c => (h.chart2 c).isPlaneModel.monic, h.natDegree_eq, fun c => ?_, fun c => (h.chart2 c).ne_zero_of_ne_zero.1,
    fun c => (h.chart2 c).isPlaneModel, fun c => (h.chart2 c).is_separating_parameter2, h.xEq, h.yEq⟩
  have := (h.chart2 c).isDeg
  rwa [h.natDegree_eq c] at this

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem PlaneChartConditions.base_chart_properties (h : σ.PlaneChartConditions ξ υ G N) :
    IsPlaneModel ξ υ (G σ.baseChart) ∧ IsSeparatingElement k ξ ∧ aevalAeval ξ υ (derivative (G σ.baseChart)) ≠ 0 := by
  have hp := h.isPlaneModel σ.baseChart
  have hs := h.is_separating_parameter2 σ.baseChart
  rw [h.xEq, h.yEq] at hp
  rw [h.xEq] at hs
  exact ⟨hp, hs, hp.derivative_ne_zero_iff_separating.2 hs⟩

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem PlaneChartConditions.base_numerator_ne_zero (h : σ.PlaneChartConditions ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (N (σ.s c 0)) ≠ 0 := by
  intro e
  apply h.ne_zero c
  simp only [chartTriple, baseSectionEval, normalizedEval, e, zero_div]

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem PlaneChartConditions.chart_ratio_mul_base_numerator2 (h : σ.PlaneChartConditions ξ υ G N) (c : σ.Γ) (j : Fin 3) :
    σ.chartTriple ξ υ G N c j / σ.chartTriple ξ υ G N c 0 * aevalAeval ξ υ (N (σ.s c 0)) =
      aevalAeval ξ υ (N (σ.s c j)) := by
  have h1 := h.base_chart_properties.2.2
  have h2 := h.base_numerator_ne_zero c
  simp only [chartTriple, baseSectionEval, normalizedEval]
  field_simp

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem PlaneChartConditions.chartX_mul_numerator (h : σ.PlaneChartConditions ξ υ G N) (c : σ.Γ) :
    σ.chartX3 ξ υ G N c * aevalAeval ξ υ (N (σ.s c 0)) = aevalAeval ξ υ (N (σ.s c 1)) :=
  h.chart_ratio_mul_base_numerator2 c 1

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem PlaneChartConditions.chartY_mul_numerator (h : σ.PlaneChartConditions ξ υ G N) (c : σ.Γ) :
    σ.chartY3 ξ υ G N c * aevalAeval ξ υ (N (σ.s c 0)) = aevalAeval ξ υ (N (σ.s c 2)) :=
  h.chart_ratio_mul_base_numerator2 c 2

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem PlaneChartConditions.homogenized_derivative_eval (h : σ.PlaneChartConditions ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (σ.homogenizedDerivative G N c) = aevalAeval ξ υ (N (σ.s c 0)) ^ (σ.chartDegree2 - 1) *
      aevalAeval (σ.chartX3 ξ υ G N c) (σ.chartY3 ξ υ G N c) (derivative (G c)) :=
  aeval_aeval_homogenized_substitution (h.chartX_mul_numerator c) (h.chartY_mul_numerator c) (h.isDeg c).derivative2

private theorem PlaneChartConditions.transition_derivative_eval (h : σ.PlaneChartConditions ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (σ.chartTransitionOperator G N c) = aevalAeval ξ υ (derivative (G σ.baseChart)) *
      aevalAeval ξ υ (N (σ.s c 0)) ^ 2 * derivativeWrt k ξ (σ.chartX3 ξ υ G N c) := by
  obtain ⟨hp, hξ, -⟩ := h.base_chart_properties
  have hD : ∀ u, aevalAeval ξ υ (curveDerivation2 (G σ.baseChart) u) =
      aevalAeval ξ υ (derivative (G σ.baseChart)) * derivativeWrt k ξ (aevalAeval ξ υ u) := fun u => by
    have := eval_curveDerivation_mul_dx (derivativeWrt k ξ) hp.aeval_eq_zero u
    rwa [derivative_self hξ, mul_one] at this
  have ha := h.chartX_mul_numerator c
  have hx := congrArg (derivativeWrt k ξ) ha
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hx
  simp only [chartTransitionOperator, weightedCurveOperator, map_sub, map_mul, hD]
  linear_combination (-(aevalAeval ξ υ (derivative (G σ.baseChart)) * aevalAeval ξ υ (N (σ.s c 0)))) * hx +
    (aevalAeval ξ υ (derivative (G σ.baseChart)) * derivativeWrt k ξ (aevalAeval ξ υ (N (σ.s c 0)))) * ha

private theorem chartDegree_eq_pred_succ (σ : RectangleRepresentation) : σ.chartDegree2 = (σ.chartDegree2 - 1) + 1 := by
  have := σ.two_le
  unfold chartDegree2
  omega

theorem PlaneChartConditions.numerator_relation_iff (h : σ.PlaneChartConditions ξ υ G N) (c : σ.Γ) {w : ℕ} (u : k[X][Y]) {u' : k[X][Y]}
    (hu' : TotalDegreeLE (w * σ.chartDegree2 ^ 2) u') :
    σ.IsChartTransition G N c w u u' ↔ σ.baseSectionEval ξ υ G w u = σ.chartSectionEval ξ υ G N c w u' := by
  obtain ⟨hp, -, hy0⟩ := h.base_chart_properties
  have hd := h.base_numerator_ne_zero c
  have hgy : aevalAeval (σ.chartX3 ξ υ G N c) (σ.chartY3 ξ υ G N c) (derivative (G c)) ≠ 0 :=
    (h.isPlaneModel c).derivative_ne_zero_iff_separating.2 (h.is_separating_parameter2 c)
  rw [IsChartTransition, ← hp.aeval_aeval_eq_zero_iff_dvd, map_sub, sub_eq_zero]
  simp only [map_mul, map_pow, h.homogenized_derivative_eval c, h.transition_derivative_eval c,
    aeval_aeval_homogenized_substitution (h.chartX_mul_numerator c) (h.chartY_mul_numerator c) hu', baseSectionEval, chartSectionEval, normalizedEval]
  obtain ⟨m, hm⟩ : ∃ m, σ.chartDegree2 = m + 1 := ⟨_, σ.chartDegree_eq_pred_succ⟩
  rw [hm, Nat.add_sub_cancel, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ hy0) (pow_ne_zero _ hgy)]
  refine Iff.trans ?_ (mul_right_inj' (pow_ne_zero (w * ((m + 1) ^ 2 + 2)) hd))
  constructor <;> intro H <;> linear_combination H

theorem PlaneChartConditions.transition_base_eq (h : σ.PlaneChartConditions ξ υ G N) (w : ℕ) (u : k[X][Y]) :
    σ.chartSectionEval ξ υ G N σ.baseChart w u = σ.baseSectionEval ξ υ G w u := by
  rw [chartSectionEval, h.xEq, h.yEq, derivative_self h.base_chart_properties.2.1, one_pow, mul_one]

theorem PlaneChartConditions.valuation_transition (h : σ.PlaneChartConditions ξ υ G N) {c : σ.Γ} {P : Place2 k K}
    (hP : σ.chartGoodAt ξ υ G N c P) (w : ℕ) (u : k[X][Y]) :
    P.1 (σ.chartSectionEval ξ υ G N c w u) =
      P.1 (aevalAeval (σ.chartX3 ξ υ G N c) (σ.chartY3 ξ υ G N c) u) * WithZero.exp (((w : ℤ) • differentialDivisor k ξ) P) := by
  obtain ⟨-, hξ, -⟩ := h.base_chart_properties
  have hxc := h.is_separating_parameter2 c
  have hD : derivativeWrt k ξ (σ.chartX3 ξ υ G N c) ≠ 0 := (isSeparating_iff_derivative_ne_zero hξ).1 hxc
  have h0 : differentialOrder k (σ.chartX3 ξ υ G N c) P = 0 :=
    IsRegularChartAt.differentialOrder_eq_zero hP (h.monic c) (h.isPlaneModel c).aeval_eq_zero (h.isPlaneModel c).heightBound22
  have hDEq := congrArg (fun D : Divisor3 k K => D P) (differentialDivisor_change hξ hxc)
  simp only [Finsupp.add_apply, principal_divisor_apply, differentialDivisor_apply hxc, h0] at hDEq
  have hValExp : P.1 (derivativeWrt k ξ (σ.chartX3 ξ υ G N c)) = WithZero.exp (differentialDivisor k ξ P) := by
    rw [Place2.v_eq_sum_V P hD]
    congr 1
    omega
  obtain ⟨-, hP2⟩ := id hP
  rw [chartSectionEval, normalizedEval, map_mul, map_div₀, map_pow, map_pow, hP2, one_pow, div_one, hValExp,
    Finsupp.smul_apply, WithZero.exp_zsmul, zpow_natCast]

theorem PlaneChartConditions.mem_pluricanonical_of_cover (h : σ.PlaneChartConditions ξ υ G N)
    (hcov : ∀ P : Place2 k K, σ.chartGoodAt ξ υ G N (σ.base 0) P ∨ σ.chartGoodAt ξ υ G N (σ.base 1) P) {w : ℕ}
    {u u' : k[X][Y]} (hu : σ.baseSectionEval ξ υ G w u = σ.chartSectionEval ξ υ G N (σ.base 1) w u') :
    σ.baseSectionEval ξ υ G w u ∈ pluricanonicalSpace k ξ w := by
  rw [pluricanonicalSpace, mem_riemann_roch_iff_valuation_le]
  intro P
  have key : ∀ c, σ.chartGoodAt ξ υ G N c P → ∀ v,
      P.1 (σ.chartSectionEval ξ υ G N c w v) ≤ WithZero.exp (((w : ℤ) • differentialDivisor k ξ) P) := by
    intro c hc v
    rw [h.valuation_transition hc]
    obtain ⟨hx1, -⟩ := id hc
    have hy1 := valuation_root_le_one_of_monic P (h.monic c) (h.isPlaneModel c).aeval_eq_zero hx1
    exact mul_le_of_le_one_left' (valuation_aevalAeval_le_one P hx1 hy1 v)
  rcases hcov P with hc | hc
  · rw [← h.transition_base_eq]
    exact key _ hc u
  · rw [hu]
    exact key _ hc u'

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem PlaneChartConditions.derivative_numerator_eval (h : σ.PlaneChartConditions ξ υ G N) (c : σ.Γ) :
    σ.baseSectionEval ξ υ G (4 * σ.chartDegree2) (N (σ.s c 0) * σ.homogenizedDerivative G N c) =
      scaledPlaneDerivative (σ.chartTriple ξ υ G N c) (G c) := by
  have hy0 := h.base_chart_properties.2.2
  rw [scaledPlaneDerivative, h.natDegree_eq c, baseSectionEval, normalizedEval, map_mul, h.homogenized_derivative_eval c]
  simp only [chartTriple, baseSectionEval, normalizedEval]
  obtain ⟨m, hm⟩ : ∃ m, σ.chartDegree2 = m + 1 := ⟨_, σ.chartDegree_eq_pred_succ⟩
  rw [hm, Nat.add_sub_cancel, div_pow, ← pow_mul]
  ring

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem PlaneChartConditions.homogeneous_numerator_eval (h : σ.PlaneChartConditions ξ υ G N) (c : σ.Γ) (d : ℕ) (q : k[X][Y]) :
    σ.baseSectionEval ξ υ G (4 * d) (σ.evalHomogenizedNumerator N c d q) =
      homogeneousEval4 d q (σ.chartTriple ξ υ G N c 0) (σ.chartTriple ξ υ G N c 1) (σ.chartTriple ξ υ G N c 2) := by
  have hy0 := h.base_chart_properties.2.2
  simp only [chartTriple, baseSectionEval, normalizedEval, evalHomogenizedNumerator, map_homogeneous_eval2]
  rw [homogeneous_div_scale _ _ _ _ _ _ (pow_ne_zero _ hy0), ← pow_mul]
  congr 2
  ring

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem chart_coords_congr2 {N' : σ.coefficientSpace → k[X][Y]} (hN : ∀ c j, N' (σ.s c j) = N (σ.s c j)) :
    σ.chartTriple ξ υ G N' = σ.chartTriple ξ υ G N := by
  funext c j
  simp only [chartTriple, hN]

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem IsPlaneAtlas.congr (h : σ.IsPlaneAtlas ξ υ G N) {N' : σ.coefficientSpace → k[X][Y]} (hN : ∀ c j, N' (σ.s c j) = N (σ.s c j))
    (hmem : ∀ s, σ.sectionValue3 ξ υ G N' s ∈ pluricanonicalSpace k ξ (σ.wt s)) : σ.IsPlaneAtlas ξ υ G N' := by
  have e : σ.chartTriple ξ υ G N' = σ.chartTriple ξ υ G N := chart_coords_congr2 hN
  refine ⟨h.genusEq, h.natDegree_eq, fun c => ?_, ?_, ?_, hmem, fun P => ?_, h.degreeEq2⟩
  · rw [e]
    exact h.chart2 c
  · simp only [chartX3, e]
    exact h.xEq
  · simp only [chartY3, e]
    exact h.yEq
  · simp only [chartGoodAt, chartX3, chartY3, e]
    exact h.cover P

end RectangleRepresentation

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem weightedQuotient_mul (x y : K) (G : k[X][Y]) (n w w' : ℕ) (u u' : k[X][Y]) :
    normalizedEval x y G n (w + w') (u * u') = normalizedEval x y G n w u * normalizedEval x y G n w' u' := by
  rw [normalizedEval, normalizedEval, normalizedEval, map_mul, add_mul, pow_add, mul_div_mul_comm]

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem weightedQuotient_pow (x y : K) (G : k[X][Y]) (n w m : ℕ) (u : k[X][Y]) :
    normalizedEval x y G n (m * w) (u ^ m) = normalizedEval x y G n w u ^ m := by
  rw [normalizedEval, normalizedEval, map_pow, div_pow, ← pow_mul]
  congr 2
  ring

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem weightedQuotient_sum {α : Type} (s : Finset α) (x y : K) (G : k[X][Y]) (n w : ℕ) (t : α → k)
    (u : α → k[X][Y]) : normalizedEval x y G n w (∑ a ∈ s, t a • u a) = ∑ a ∈ s, t a • normalizedEval x y G n w (u a) := by
  simp only [normalizedEval, map_sum, map_smul, Finset.sum_div, smul_div_assoc]

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
theorem IsPlaneModel.weightedQuotient_eq_iff_dvd {x y : K} {G : k[X][Y]} (h : IsPlaneModel x y G) (hx : IsSeparatingElement k x)
    (n w : ℕ) (u u' : k[X][Y]) : normalizedEval x y G n w u = normalizedEval x y G n w u' ↔ G ∣ u - u' := by
  have hy := h.derivative_ne_zero_iff_separating.2 hx
  rw [normalizedEval, normalizedEval, div_left_inj' (pow_ne_zero _ hy), ← sub_eq_zero, ← map_sub, h.aeval_aeval_eq_zero_iff_dvd]

end ArithmeticCore.FrobeniusProjectiveFiltration
