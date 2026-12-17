/- Reading edition
Chains size estimates through iterated jumps for numerator, denominator, auxiliary
polynomials, χ and powers of the normalized constant coefficient attached to a chart frame
with low-degree representatives.
-/

module
public import P.Arithmetic.C.ChartFrameRationalExpressionBoundsPart2
public import P.Arithmetic.C.ChartTraceAndCharacteristicBounds
public import P.Arithmetic.R.ReducedPlanePolynomialSize
public import P.Arithmetic.B.BoundedRationalExpressionClosure
public import P.Arithmetic.U.UniformChartPairArithmeticData

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace ChartFrameData

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} {C : ChartFrameData la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}

private theorem size_le_of_lowDegreeRep_iterate {H : ℕ → ℕ} (hH : Good H) {i : ℕ} {A : s.σ.Γ} {N : X.F[X][Y]} {u : X.K}
    (hE : (scaledHeightSize X.F J).bivariatePolySize.size (C.G A) ≤ H^[i] b) (hN : C.IsLowDegreeRep A N u)
    (hu : C.HasBoundedChartExpression J A (H^[i] b) u) : (scaledHeightSize X.F J).bivariatePolySize.size N ≤ H^[i + 60] b := by
  have hDegLt : N.degree < (C.G A).natDegree := by
    rw [(C.localCharts A).natDegree_eq3 s.σ.two_le]
    exact hN.degree_lt
  have hu' : HasBoundedRationalExpression2 X.F J (C.chartX3 A) (C.chartY3 A) (H^[i] b)
      (aevalAeval (C.chartX3 A) (C.chartY3 A) N) := by
    rw [hN.eq]
    exact hu
  exact IsPlaneModel.size_le_of_bounded_eval_of_degree_lt hH (C.localCharts A).plane_model hE hDegLt hu'

variable (hG : Good G) (hs : s.PolynomialSizeBound b) (h : C.ChartExpressionBounds J b)
  {A B : s.σ.Γ} {P : RationalEquationData X.F} (hP : C.IsCoverCertificate A B P)
include hG hs h

omit hs in
theorem ChartExpressionBounds.size_rep_le_jump {N : X.F[X][Y]} {u : X.K} (hN : C.IsLowDegreeRep A N u) (hu : C.HasBoundedChartExpression J A b u) :
    (scaledHeightSize X.F J).bivariatePolySize.size N ≤ jump2 G b :=
  hG.le_jump_of_billion_iterates (n := 0 + 60) (by norm_num) (size_le_of_lowDegreeRep_iterate hG (i := 0) (h.equation2 A) hN hu)

include hP

omit hs in
theorem ChartExpressionBounds.size_num_le_jump_two : (scaledHeightSize X.F J).bivariatePolySize.size P.num ≤ jump2^[2] G b := by
  have hH := hG.jump_iterate_step_bounded 1
  have h1 : C.HasBoundedChartExpression J A ((jump2^[1] G)^[1] b) (C.chartDerivative2 A) := h.chartDerivative2 hG A A
  have h0 : C.HasBoundedChartExpression J A ((jump2^[1] G)^[1] b) (C.coordinateRatio4 A B 1) := (h.ratio A B 1).mono (hH.of_le2 1 le_rfl)
  have hE : (scaledHeightSize X.F J).bivariatePolySize.size (C.G A) ≤ (jump2^[1] G)^[2] b := hH.of_le2 2 (h.equation2 A)
  exact hG.le_next_jump_of_billion_iterates (k := 1) (n := 2 + 60) (by norm_num)
    (size_le_of_lowDegreeRep_iterate hH hE hP.num (HasBoundedRationalExpression2.mul hH h0 h1))

omit hs in
theorem ChartExpressionBounds.size_den_le_jump_two : (scaledHeightSize X.F J).bivariatePolySize.size P.den ≤ jump2^[2] G b := by
  have hH := hG.jump_iterate_step_bounded 1
  have h1 : C.HasBoundedChartExpression J A ((jump2^[1] G)^[1] b) (C.chartDerivative2 A) := h.chartDerivative2 hG A A
  have h0 : C.HasBoundedChartExpression J A ((jump2^[1] G)^[1] b) (C.coordinateRatio4 A B 0) := (h.ratio A B 0).mono (hH.of_le2 1 le_rfl)
  have hE : (scaledHeightSize X.F J).bivariatePolySize.size (C.G A) ≤ (jump2^[1] G)^[2] b := hH.of_le2 2 (h.equation2 A)
  exact hG.le_next_jump_of_billion_iterates (k := 1) (n := 2 + 60) (by norm_num)
    (size_le_of_lowDegreeRep_iterate hH hE hP.den (HasBoundedRationalExpression2.mul hH h0 h1))

theorem ChartExpressionBounds.size_n_le_jump : (scaledHeightSize X.F J).doubleCoverPoly.size P.n ≤ jump2 G b := by
  rw [hP.n_eq]
  have hpd : s.σ.chartDegree2 ≤ G^[0 + 3] b := hs.model.plane_degree_le_iterate (i := 0) hG
  have hE : (scaledHeightSize X.F J).bivariatePolySize.size (C.G A) ≤ G^[3] b := hG.of_le2 3 (h.equation2 A)
  have hd : (scaledHeightSize X.F J).doubleCoverPoly.size (C.additional_joint_input_proof A) ≤ G^[3 + 9] b := (scaledHeightSize X.F J).derivativeResultant_size_le hG hpd hE
  have hk : s.coverExponent ≤ G^[3 + 9] b := hG.up (hs.pair_power_le_iterate (i := 0) hG) (by norm_num)
  exact hG.le_jump_of_billion_iterates (n := 3 + 9 + 1) (by norm_num) ((scaledHeightSize X.F J).doubleCoverPoly.twice_pow_le hG hd hk)

theorem ChartExpressionBounds.size_aux_le_jump_two : (scaledHeightSize X.F J).bivariatePolySize.size P.leftPoly3 ≤ jump2^[2] G b := by
  have hH := hG.jump_iterate_step_bounded 1
  have hn : (scaledHeightSize X.F J).doubleCoverPoly.size P.n ≤ (jump2^[1] G)^[1] b := h.size_n_le_jump hG hs hP
  have hx : C.HasBoundedChartExpression J A ((jump2^[1] G)^[0 + 1] b) (C.chartX3 A) := HasBoundedRationalExpression2.left hH
  have ha := HasBoundedRationalExpression2.aeval hH hx hn
  have hpd : s.σ.chartDegree2 ≤ (jump2^[1] G)^[1] b :=
    hG.le_jump_of_billion_iterates (n := 0 + 3) (by norm_num) (hs.model.plane_degree_le_iterate (i := 0) hG)
  have h1 : C.HasBoundedChartExpression J A ((jump2^[1] G)^[1] b) (C.chartDerivative2 A) := h.chartDerivative2 hG A A
  have hp := HasBoundedRationalExpression2.pow hH h1 hpd
  have hq := HasBoundedRationalExpression2.isBetweenAt_of_affine hH ha (hp.up hH (by norm_num))
  have hE : (scaledHeightSize X.F J).bivariatePolySize.size (C.G A) ≤ (jump2^[1] G)^[1 + 5 + 1] b := hH.of_le2 _ (h.equation2 A)
  exact hG.le_next_jump_of_billion_iterates (k := 1) (n := 1 + 5 + 1 + 60) (by norm_num) (size_le_of_lowDegreeRep_iterate hH hE hP.polar hq)

theorem ChartExpressionBounds.size_chi_le_jump_three : (scaledHeightSize X.F J).bivariatePolySize.size P.χ ≤ jump2^[3] G b := by
  rw [hP.eqn]
  have hH := hG.jump_iterate_step_bounded 2
  have hIterLe : jump2 G b ≤ (jump2^[2] G)^[1] b := hG.le_jump_iterate_of_le_count (k := 1) le_rfl (by norm_num)
  have hpd : s.σ.chartDegree2 ≤ (jump2^[2] G)^[1] b :=
    (hG.le_jump_of_billion_iterates (n := 0 + 3) (by norm_num) (hs.model.plane_degree_le_iterate (i := 0) hG)).trans hIterLe
  have h0 : C.HasBoundedChartExpression J A ((jump2^[2] G)^[1] b) (C.coordinateRatio4 A B 0) := (h.ratio A B 0).mono (hH.of_le2 1 le_rfl)
  have h1 : C.HasBoundedChartExpression J A ((jump2^[2] G)^[1 + 1] b) (C.chartDerivative2 B) := (h.chartDerivative2 hG A B).mono (hIterLe.trans (hH.up le_rfl (by norm_num)))
  have hu : C.HasBoundedChartExpression J A ((jump2^[2] G)^[1 + 1 + 1] b) (C.scaledPolarValue A B) :=
    HasBoundedRationalExpression2.mul hH (HasBoundedRationalExpression2.pow hH h0 hpd) h1
  have hb : b ≤ (jump2^[2] G)^[3] b := hH.of_le2 3 le_rfl
  have hc := ChartExpressionBounds.char_poly_size_le_double_jump hG (hs.mono hb) (h.mono hb) (.inl A) hu (C.transition_factor_bounded A B).1
  exact hG.le_next_jump_of_billion_iterates (k := 2) (n := 3 + 1) (by norm_num) (hG.le_succ_iterate_of_le_jump_level (k := 2) le_rfl hc)

theorem ChartExpressionBounds.size_constCoeff_pow_le_jump_four : (scaledHeightSize X.F J).doubleCoverPoly.size (P.normalizedConstantCoeff ^ s.coverExponent) ≤ jump2^[4] G b := by
  have hH := hG.jump_iterate_step_bounded 3
  have hχ : (scaledHeightSize X.F J).bivariatePolySize.size P.χ ≤ (jump2^[3] G)^[1] b := h.size_chi_le_jump_three hG hs hP
  have hc0 : (scaledHeightSize X.F J).doubleCoverPoly.size (P.χ.coeff 0) ≤ (jump2^[3] G)^[1 + 1] b :=
    (scaledHeightSize X.F J).doubleCoverPoly.size_coeff_le_iterate hH hχ 0
  have hc : (scaledHeightSize X.F J).size P.lcInv ≤ (jump2^[3] G)^[1 + 1 + 1] b := by
    rw [hP.lcInv, ChartFrameData.leadCoeffInv, scaled_height_size_inv, ← hP.eqn]
    exact (scaledHeightSize X.F J).size_coeff_le_iterate hH hc0 _
  have hm : (scaledHeightSize X.F J).doubleCoverPoly.size P.normalizedConstantCoeff ≤ (jump2^[3] G)^[3 + 1] b :=
    (scaledHeightSize X.F J).doubleCoverPoly.val_prod_le_add hH ((scaledHeightSize X.F J).polySize_C_le_iterate hH hc) (hc0.trans (hH.up le_rfl (by norm_num)))
  have hk : s.coverExponent ≤ (jump2^[3] G)^[3 + 1] b :=
    hH.up (i := 1) (hG.le_jump_iterate_of_le_count (k := 1)
      (hG.le_jump_of_billion_iterates (n := 0 + 5) (by norm_num) (hs.pair_power_le_iterate (i := 0) hG)) (by norm_num)) (by norm_num)
  exact hG.le_next_jump_of_billion_iterates (k := 3) (n := 3 + 1 + 1) (by norm_num) ((scaledHeightSize X.F J).doubleCoverPoly.twice_pow_le hH hm hk)

end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
