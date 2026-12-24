/- Reading edition
Evaluates a curve operator on chart coordinates as a product of polar terms and
differential ratios. It shows it is nonzero and that a power quotient is integral, giving
pluricanonical quotient data.
-/

module
public import P.Arithmetic.C.ChartNumeratorsAndTransitionResultants
public import P.Arithmetic.S.SeparatingChartResultantCriteria
public import P.Arithmetic.B.BivariateCurveDerivationRules
public import P.Arithmetic.V.ValuationBoundsAndChartIntegrality
public import P.Arithmetic.T.TotalDegreeAndHomogeneousEvaluation

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace ChartFrameData

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} (C : ChartFrameData la X e) (A B : s.σ.Γ) {num den : X.F[X][Y]}
  (hnum : C.IsLowDegreeRep A num (C.coordinateRatio4 A B 1 * C.chartDerivative2 A))
  (hden : C.IsLowDegreeRep A den (C.coordinateRatio4 A B 0 * C.chartDerivative2 A))
include hnum hden

omit hnum hden in
private theorem differential_ratio_ne_zero : derivativeWrt X.F (C.chartX3 A) (C.chartX3 B) ≠ 0 := by
  have hA' := ((C.localCharts A).plane_model).transcendental
  have hA := separating_of_transcendental_map X.closure2 X.L hA'
  have hB := separating_of_transcendental_map X.closure2 X.L ((C.localCharts B).plane_model).transcendental
  intro h0
  have h1 := derivative_chain_rule2 hA hB (algebraMap X.K X.L (C.chartX3 A))
  rw [derivative_self hA, ← differential_base_change X.closure2 X.L hA', h0, map_zero, zero_mul] at h1
  exact one_ne_zero h1
theorem operator_eval_eq :
    aevalAeval (C.chartX3 A) (C.chartY3 A) (weightedCurveOperator (C.G A) den num) =
      C.chartDerivative2 A * (C.coordinateRatio4 A B 0 * C.chartDerivative2 A) ^ 2 * derivativeWrt X.F (C.chartX3 A) (C.chartX3 B) := by
  have hp := (C.localCharts A).plane_model
  have hd : derivativeWrt X.F (C.chartX3 A) (C.chartX3 A) = 1 :=
    FrobeniusPointReduction.deriv_self_of_transcendental X.closure2 X.L hp.transcendental
  have hEvalComp (u : X.F[X][Y]) : aevalAeval (C.chartX3 A) (C.chartY3 A) (curveDerivation2 (C.G A) u) =
      C.chartDerivative2 A * derivativeWrt X.F (C.chartX3 A) (aevalAeval (C.chartX3 A) (C.chartY3 A) u) := by
    simpa [hd] using eval_curveDerivation_mul_dx (derivativeWrt X.F (C.chartX3 A)) hp.aeval_eq_zero u
  obtain ⟨hANeZero5, hP, -⟩ := (C.localCharts A).ne_zero_of_ne_zero
  obtain ⟨hB0, -, -⟩ := (C.localCharts B).ne_zero_of_ne_zero
  have hq : aevalAeval (C.chartX3 A) (C.chartY3 A) num =
      C.chartX3 B * aevalAeval (C.chartX3 A) (C.chartY3 A) den := by
    rw [hnum.eq, hden.eq]
    simp only [coordinateRatio4, chartX3, chartX]
    field_simp
  simp only [weightedCurveOperator, map_sub, map_mul, hEvalComp]
  rw [← hden.eq, hq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem operator_eval_ne_zero : aevalAeval (C.chartX3 A) (C.chartY3 A) (weightedCurveOperator (C.G A) den num) ≠ 0 := by
  obtain ⟨hANeZero5, hP, -⟩ := (C.localCharts A).ne_zero_of_ne_zero
  obtain ⟨hB0, -, -⟩ := (C.localCharts B).ne_zero_of_ne_zero
  rw [C.operator_eval_eq A B hnum hden]
  refine mul_ne_zero (mul_ne_zero hP (pow_ne_zero _ (mul_ne_zero ?_ hP))) (C.differential_ratio_ne_zero A B)
  simp only [coordinateRatio4]
  exact div_ne_zero hB0 hANeZero5

omit hnum hden in
private theorem valuation_aeval_le_one2 {P : Place2 X.closure2 X.L} {t : X.L} (ht : P.1 t ≤ 1) (q : X.F[X]) :
    P.1 (aeval t q) ≤ 1 := by
  rw [← aeval_map_algebraMap X.closure2]
  exact valuation_aeval_le_one4 P ht _

omit hnum hden in
private theorem valuation_algebra_map_eq_one8 (P : Place2 X.closure2 X.L) {c : X.F} (hc : c ≠ 0) :
    P.1 (algebraMap X.F X.L c) = 1 := by
  have h0 : algebraMap X.F X.L c ≠ 0 := (_root_.map_ne_zero _).2 hc
  rw [P.v_eq_sum_V h0, IsScalarTower.algebraMap_apply X.F X.closure2 X.L, P.order_algebraMap, neg_zero, WithZero.exp_zero]

private theorem quotient_integral (hlc : C.leadCoeffInv A B ≠ 0) :
    (C.eventual_base_mem (.inl A)).IsIntegralOverParameter (aeval (C.chartX3 A) ((C.additional_joint_input_proof A * C.normalizedConstantCoeff2 A B) ^ (s.coverExponent - 1)) /
      aevalAeval (C.chartX3 A) (C.chartY3 A) (weightedCurveOperator (C.G A) den num)) := by
  have hA : IsSeparatingPlaneChart _ _ _ := C.localCharts A
  have hB : IsSeparatingPlaneChart _ _ _ := C.localCharts B
  have hChartA := (C.localCharts A).plane_model
  have hg := s.σ.two_le
  have hinj := map_injective _ (algebraMap X.F X.closure2).injective
  have hnA : ((C.G A).map (mapRingHom (algebraMap X.F X.closure2))).natDegree = s.σ.chartDegree2 := by
    rw [natDegree_map_eq_of_injective hinj, (C.localCharts A).natDegree_eq3 hg]
    rfl
  have hn1 : 1 ≤ s.σ.chartDegree2 := by simp only [RectangleRepresentation.chartDegree2]; omega
  have hRelation := C.operator_eval_ne_zero A B hnum hden
  set J := aevalAeval (C.chartX3 A) (C.chartY3 A) (weightedCurveOperator (C.G A) den num) with hIndexJ
  have hxA : algebraMap X.K X.L (C.chartX3 A) = chartX fun i => algebraMap X.K X.L (evalLinearTriple e (la A) i) :=
    map_div₀ _ _ _
  have hyA : algebraMap X.K X.L (C.chartY3 A) = chartY fun i => algebraMap X.K X.L (evalLinearTriple e (la A) i) :=
    map_div₀ _ _ _
  have hxB : algebraMap X.K X.L (C.chartX3 B) = chartX fun i => algebraMap X.K X.L (evalLinearTriple e (la B) i) :=
    map_div₀ _ _ _
  have hMapEval2 (q : X.F[X][Y]) : algebraMap X.K X.L (aevalAeval (C.chartX3 A) (C.chartY3 A) q) =
      aevalAeval (chartX fun i => algebraMap X.K X.L (evalLinearTriple e (la A) i))
        (chartY fun i => algebraMap X.K X.L (evalLinearTriple e (la A) i)) (q.map (mapRingHom (algebraMap X.F X.closure2))) := by
    rw [FrobeniusPointReduction.algebra_map_aeval_aeval, hxA, hyA, FrobeniusPointReduction.aeval_aeval_map_algebra_map]
  have hMapEval (q : X.F[X]) : algebraMap X.K X.L (aeval (C.chartX3 A) q) =
      aeval (chartX fun i => algebraMap X.K X.L (evalLinearTriple e (la A) i)) q := by
    rw [← hxA, aeval_algebraMap_apply]
  refine integral_of_nonneg_orders_base_change X.closure2 X.L hChartA.transcendental fun P hP => ?_
  have hx : P.1 (chartX fun i => algebraMap X.K X.L (evalLinearTriple e (la A) i)) ≤ 1 := by
    rw [← hxA, ← Place2.order_nonneg_iff_valuation_le_one2]
    exact hP
  have he : s.coverExponent - 1 ≠ 0 := by
    simp only [WeightedBasisSetup.coverExponent]
    have := Nat.one_le_pow 2 _ hn1
    omega
  rw [map_pow]
  rcases eq_or_ne (aeval (C.chartX3 A) (C.additional_joint_input_proof A * C.normalizedConstantCoeff2 A B)) 0 with h0 | h0
  · rw [h0, zero_pow he, zero_div, map_zero]
    simp [Place2.ord2]
  have hJMapNe : algebraMap X.K X.L J ≠ 0 := (_root_.map_ne_zero _).2 hRelation
  have hProdMapNe : algebraMap X.K X.L (aeval (C.chartX3 A) (C.additional_joint_input_proof A * C.normalizedConstantCoeff2 A B)) ≠ 0 :=
    (_root_.map_ne_zero _).2 h0
  rw [map_div₀, map_pow, Place2.order_div7 P (pow_ne_zero _ hProdMapNe) hJMapNe, Place2.order_pow13]
  have ha : 0 ≤ P.ord2 (algebraMap X.K X.L (aeval (C.chartX3 A) (C.additional_joint_input_proof A * C.normalizedConstantCoeff2 A B))) := by
    rw [Place2.order_nonneg_iff_valuation_le_one2, hMapEval]
    exact valuation_aeval_le_one2 hx _
  have hValJLe : P.ord2 (algebraMap X.K X.L J) ≤
      (s.coverExponent - 1 : ℕ) * P.ord2 (algebraMap X.K X.L (aeval (C.chartX3 A) (C.additional_joint_input_proof A * C.normalizedConstantCoeff2 A B))) := by
    rcases ha.eq_or_lt with ha0 | hA7
    · have hsplit : algebraMap X.K X.L (aeval (C.chartX3 A) (C.additional_joint_input_proof A * C.normalizedConstantCoeff2 A B)) =
          algebraMap X.K X.L (aeval (C.chartX3 A) (C.additional_joint_input_proof A)) *
            algebraMap X.K X.L (aeval (C.chartX3 A) (C.normalizedConstantCoeff2 A B)) := by
        rw [map_mul, map_mul]
      rw [hsplit] at hProdMapNe
      have hr0 := left_ne_zero_of_mul hProdMapNe
      have hm0 := right_ne_zero_of_mul hProdMapNe
      have hValFirstNonneg : 0 ≤ P.ord2 (algebraMap X.K X.L (aeval (C.chartX3 A) (C.additional_joint_input_proof A))) := by
        rw [Place2.order_nonneg_iff_valuation_le_one2, hMapEval]
        exact valuation_aeval_le_one2 hx _
      have hValSecondNonneg : 0 ≤ P.ord2 (algebraMap X.K X.L (aeval (C.chartX3 A) (C.normalizedConstantCoeff2 A B))) := by
        rw [Place2.order_nonneg_iff_valuation_le_one2, hMapEval]
        exact valuation_aeval_le_one2 hx _
      have hsum := ha0
      rw [hsplit, P.order_mul3 hr0 hm0] at hsum
      have hr1 : P.1 (algebraMap X.K X.L (aeval (C.chartX3 A) (C.additional_joint_input_proof A))) = 1 := by
        rw [P.v_eq_sum_V hr0, show P.ord2 (algebraMap X.K X.L (aeval (C.chartX3 A) (C.additional_joint_input_proof A))) = 0 by omega, neg_zero,
          WithZero.exp_zero]
      have hm1 : P.1 (algebraMap X.K X.L (aeval (C.chartX3 A) (C.normalizedConstantCoeff2 A B))) = 1 := by
        rw [P.v_eq_sum_V hm0, show P.ord2 (algebraMap X.K X.L (aeval (C.chartX3 A) (C.normalizedConstantCoeff2 A B))) = 0 by omega,
          neg_zero, WithZero.exp_zero]
      have hgA : IsRegularChartAt (chartX fun i => algebraMap X.K X.L (evalLinearTriple e (la A) i))
          (chartY fun i => algebraMap X.K X.L (evalLinearTriple e (la A) i))
          ((C.G A).map (mapRingHom (algebraMap X.F X.closure2))) P := by
        refine hA.isPlaneModel.good_reduction_of_resultant_unit hx ?_
        rw [hnA, derivative_resultant_map, aeval_map_algebraMap, ← hMapEval]
        exact hr1
      have hχ : aevalAeval (C.chartX3 A) (C.scaledPolarValue A B) (C.charPolyOfScaledPolar A B) = 0 :=
        (C.transition_factor_bounded A B).1.aevalAeval_charPoly_eq_zero
      have hχ' : aevalAeval (chartX fun i => algebraMap X.K X.L (evalLinearTriple e (la A) i))
          (algebraMap X.K X.L (C.scaledPolarValue A B))
          ((C.charPolyOfScaledPolar A B).map (mapRingHom (algebraMap X.F X.closure2))) = 0 := by
        rw [FrobeniusPointReduction.aeval_aeval_map_algebra_map, ← hxA, ← FrobeniusPointReduction.algebra_map_aeval_aeval, hχ, map_zero]
      have hMapped := ((C.eventual_base_mem (.inl A)).charPoly_monic (C.scaledPolarValue A B)).map (mapRingHom (algebraMap X.F X.closure2))
      have hlm : algebraMap X.K X.L (aeval (C.chartX3 A) (C.normalizedConstantCoeff2 A B)) =
          algebraMap X.F X.L (C.leadCoeffInv A B) * algebraMap X.K X.L (aeval (C.chartX3 A) ((C.charPolyOfScaledPolar A B).coeff 0)) := by
        show algebraMap X.K X.L (aeval (C.chartX3 A) (Polynomial.C (C.leadCoeffInv A B) * (C.charPolyOfScaledPolar A B).coeff 0)) = _
        rw [map_mul, aeval_C, map_mul, ← IsScalarTower.algebraMap_apply]
      rw [hlm, map_mul, valuation_algebra_map_eq_one8 P hlc, one_mul] at hm1
      have hconst : P.1 (aeval (chartX fun i => algebraMap X.K X.L (evalLinearTriple e (la A) i))
          (((C.charPolyOfScaledPolar A B).map (mapRingHom (algebraMap X.F X.closure2))).coeff 0)) = 1 := by
        rw [coeff_map, coe_mapRingHom, aeval_map_algebraMap, ← hMapEval]
        exact hm1
      have hunit := valuation_eq_one_of_monic_unit_coeff hMapped hχ' hx hconst
      rw [C.algebraMap_transition_factor A B] at hunit
      have hgB := (hA.scaled_derivative_eq_one_iff_good hB hnA hx).1 hunit
      have hW := chart_transition_valuation_eq_one hA hB hgA hgB
      have hImageEq27 : algebraMap X.K X.L J = aevalAeval (chartX fun i => algebraMap X.K X.L (evalLinearTriple e (la A) i))
          (chartY fun i => algebraMap X.K X.L (evalLinearTriple e (la A) i))
          (derivative ((C.G A).map (mapRingHom (algebraMap X.F X.closure2)))) *
          ((algebraMap X.K X.L (evalLinearTriple e (la B) 0) / algebraMap X.K X.L (evalLinearTriple e (la A) 0)) *
            aevalAeval (chartX fun i => algebraMap X.K X.L (evalLinearTriple e (la A) i))
              (chartY fun i => algebraMap X.K X.L (evalLinearTriple e (la A) i))
              (derivative ((C.G A).map (mapRingHom (algebraMap X.F X.closure2))))) ^ 2 *
          derivativeWrt X.closure2 (chartX fun i => algebraMap X.K X.L (evalLinearTriple e (la A) i))
            (chartX fun i => algebraMap X.K X.L (evalLinearTriple e (la B) i)) := by
        rw [hIndexJ, C.operator_eval_eq A B hnum hden, map_mul, map_mul, map_pow, map_mul,
          differential_base_change X.closure2 X.L hChartA.transcendental, hxA, hxB, derivative_map, ← hMapEval2, coordinateRatio4, map_div₀]
      have hValJZero : P.ord2 (algebraMap X.K X.L J) = 0 := by
        rw [Place2.ord2, hImageEq27, hW, WithZero.log_one, neg_zero]
      rw [hValJZero, ← ha0, mul_zero]
    · have hDenBound : TotalDegreeLE s.σ.chartDegree2 den := by
        obtain ⟨N, hN, hT⟩ := C.exists_chart_coordinate_numerator A B 0
        rwa [IsLowDegreeRep.unique2 C A hden hN]
      have hNumBound : TotalDegreeLE s.σ.chartDegree2 num := by
        obtain ⟨N, hN, hT⟩ := C.exists_chart_coordinate_numerator A B 1
        rwa [IsLowDegreeRep.unique2 C A hnum hN]
      have hW := TotalDegreeLE.weightedCurveOperator ((C.localCharts A).total_degree_le hg) hDenBound hNumBound
      have hImageEq27 := hMapEval2 (weightedCurveOperator (C.G A) den num)
      rw [← hIndexJ] at hImageEq27
      have hle := eval_order_le_degree_mul_finrank hA.transcendental hA.chart_y_mem_pole_space
        (hW.map (algebraMap X.F X.closure2)) (hImageEq27 ▸ hJMapNe) P
      rw [← hImageEq27, ← hA.isPlaneModel.natDegree_eq, hnA] at hle
      have hpp : ((s.coverExponent - 1 : ℕ) : ℤ) = 4 * (s.σ.chartDegree2 : ℤ) ^ 2 - 1 := by
        simp only [WeightedBasisSetup.coverExponent]
        have := Nat.one_le_pow 2 _ hn1
        push_cast [Nat.cast_sub (by omega : 1 ≤ 4 * s.σ.chartDegree2 ^ 2)]
        ring
      rw [hpp]
      have hOneLeDeg : (1 : ℤ) ≤ s.σ.chartDegree2 := by exact_mod_cast hn1
      rw [show (8 * s.σ.g - 8 : ℕ) = s.σ.chartDegree2 from rfl] at hle
      push_cast at hle
      have hOneLeVal : 1 ≤ P.ord2 (algebraMap X.K X.L (aeval (C.chartX3 A) (C.additional_joint_input_proof A * C.normalizedConstantCoeff2 A B))) := hA7
      have hm := mul_le_mul_of_nonneg_left hOneLeVal (show (0 : ℤ) ≤ 4 * (s.σ.chartDegree2 : ℤ) ^ 2 - 1 by nlinarith)
      nlinarith
  linarith

theorem exists_pluricanonical_quotient (hlc : C.leadCoeffInv A B ≠ 0) :
    ∃ U, C.IsLowDegreeRep A U (aeval (C.chartX3 A) (C.additional_joint_input_proof A ^ s.coverExponent * C.normalizedConstantCoeff2 A B ^ s.coverExponent) /
      aevalAeval (C.chartX3 A) (C.chartY3 A) (weightedCurveOperator (C.G A) den num)) := by
  have hChartA := (C.localCharts A).plane_model
  have hn := (C.localCharts A).natDegree_eq3 s.σ.two_le
  have hn1 : 1 ≤ s.σ.chartDegree2 := by have := s.σ.two_le; simp only [RectangleRepresentation.chartDegree2]; omega
  obtain ⟨N, -, hN⟩ := Frame.IsIntegralOverParameter.exists_reduced_derivative_numerator (η := C.eventual_base_mem (.inl A)) (y := C.chartY3 A)
    (G := C.G A) hChartA (C.quotient_integral A B hnum hden hlc)
  obtain ⟨U', V, hUV⟩ := derivative_resultant_bezout2 (G := C.G A) (n := s.σ.chartDegree2) (by omega) hn.le
  refine ⟨(N * V * Polynomial.C (C.normalizedConstantCoeff2 A B)) %ₘ C.G A, ?_⟩
  convert C.mod_by_monic_represents_eval A (N * V * Polynomial.C (C.normalizedConstantCoeff2 A B)) using 1
  have hUV' := congrArg (aevalAeval (C.chartX3 A) (C.chartY3 A)) hUV
  rw [map_add, map_mul, map_mul, hChartA.aeval_eq_zero, zero_mul, zero_add, aevalAeval_C] at hUV'
  change aevalAeval (C.chartX3 A) (C.chartY3 A) N = _ * C.chartDerivative2 A at hN
  obtain ⟨q, hq⟩ : ∃ q, s.coverExponent = q + 1 := ⟨s.coverExponent - 1, by
    simp only [WeightedBasisSetup.coverExponent]; have := Nat.one_le_pow 2 _ hn1; omega⟩
  have hd : aeval (C.chartX3 A) (C.additional_joint_input_proof A) = C.chartDerivative2 A * aevalAeval (C.chartX3 A) (C.chartY3 A) V := hUV'.symm
  rw [map_mul (aevalAeval _ _) (N * V), map_mul (aevalAeval _ _) N V, aevalAeval_C, hN, hq, Nat.add_sub_cancel]
  simp only [map_mul, map_pow, hd]
  ring


end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
