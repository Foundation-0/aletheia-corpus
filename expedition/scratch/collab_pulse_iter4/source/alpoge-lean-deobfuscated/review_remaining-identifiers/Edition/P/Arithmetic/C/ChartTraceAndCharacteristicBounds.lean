/- Reading edition
Uses bounded projective generator changes to control trace and characteristic polynomial
sizes for regular differential coefficients, including traces of bounded products of
powers.
-/

module
public import P.Arithmetic.C.ChartFrameRationalExpressionBounds
public import P.Arithmetic.T.TraceSizeAfterProjectiveGeneratorChange
public import P.Arithmetic.C.CharacteristicPolynomialFromPowerTraces

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace ChartFrameData

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} {C : ChartFrameData la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}

private theorem equation_monic_of_degree (c : s.σ.Γ) : MonicOfDegree s.σ.chartDegree2 (C.G c) := by
  have e : (C.G c).natDegree = s.σ.chartDegree2 := (C.localCharts c).natDegree_eq3 s.σ.two_le
  refine ⟨?_, e.le⟩
  rw [← e]
  exact (C.localCharts c).plane_model.monic.coeff_natDegree

variable (hG : Good G) (hs : s.PolynomialSizeBound b) (h : C.ChartExpressionBounds J b)
include hG hs h

omit hs in
private theorem ChartExpressionBounds.exists_bounded_projective_generator_change (η : s.LineIndex) :
    ∃ L : PlaneCoordinateData Empty X.F, L.PolynomialSizeBound (scaledHeightSize X.F J) (G^[2] b) ∧ L.GeneratorChangeConditions s.σ.chartDegree2 (s.lineDegree η) ∧
      IsPlaneModel (C.chartX3 (s.lineChart η)) (C.chartY3 (s.lineChart η)) L.G ∧
      (C.eventual_base_mem η).T = L.coord2 (C.chartX3 (s.lineChart η)) := by
  rcases η with c | v
  · refine ⟨⟨C.G c, Polynomial.X, 0, 1, 1, 1, Empty.elim, Empty.elim⟩, ⟨hG.of_le2 2 (h.equation2 c),
      (scaledHeightSize X.F J).polySize_X_le_iterate hG (i := 1), (scaledHeightSize X.F J).size_zero_le_iterate hG, (scaledHeightSize X.F J).one_le_bound3 hG,
      (scaledHeightSize X.F J).one_le_bound3 hG, (scaledHeightSize X.F J).doubleCoverPoly.one_le_bound3 hG, fun c => c.elim, fun c => c.elim⟩,
      ⟨equation_monic_of_degree c, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩, (C.localCharts c).plane_model, ?_⟩
    simp [PlaneCoordinateData.coord2, PlaneCoordinateData.coordPoly3, ChartFrameData.eventual_base_mem, ChartFrameData.lineParameter2, WeightedBasisSetup.lineChart]
  · have hSubNe : C.a v.1.2.2 - C.a v.1.2.1 ≠ 0 := sub_ne_zero.2 (C.injective.ne (Ne.symm v.2.1))
    have hSizeLe : ∀ a, (scaledHeightSize X.F J).size (C.a a) ≤ G^[0] b := h.value
    have hr : (scaledHeightSize X.F J).size (C.a v.1.2.2 - C.a v.1.2.1) ≤ G^[1] b :=
      (scaledHeightSize X.F J).scheme_sub_le_sum_pair hG (hSizeLe _) (hSizeLe _)
    refine ⟨⟨C.G s.σ.baseChart, C.π, C.a v.1.2.1, C.a v.1.2.2 - C.a v.1.2.1, (C.a v.1.2.2 - C.a v.1.2.1)⁻¹, 1,
      Empty.elim, Empty.elim⟩, ⟨hG.of_le2 2 (h.equation2 _), hG.of_le2 2 h.poly, hG.of_le2 2 (h.value _),
      hG.up hr (by norm_num), ?_, (scaledHeightSize X.F J).doubleCoverPoly.one_le_bound3 hG, fun c => c.elim, fun c => c.elim⟩,
      ⟨equation_monic_of_degree _, C.monic, mul_inv_cancel₀ hSubNe⟩, (C.localCharts _).plane_model, ?_⟩
    · show (scaledHeightSize X.F J).size (C.a v.1.2.2 - C.a v.1.2.1)⁻¹ ≤ _
      rw [scaled_height_size_inv]
      exact hG.up hr (by norm_num)
    · simp [PlaneCoordinateData.coord2, PlaneCoordinateData.coordPoly3, ChartFrameData.eventual_base_mem, ChartFrameData.lineParameter2, WeightedBasisSetup.lineChart,
        div_eq_inv_mul]

omit hs in
theorem ChartExpressionBounds.trace_poly_size_le_jump (η : s.LineIndex) {u : X.K} (hu : C.HasBoundedChartExpression J (s.lineChart η) b u)
    (hreg : (C.eventual_base_mem η).IsIntegralOverParameter u) : (scaledHeightSize X.F J).doubleCoverPoly.size ((C.eventual_base_mem η).tracePoly u) ≤ jump2 G b := by
  obtain ⟨L, hL, hLSpec, hxy, hT⟩ := ChartExpressionBounds.exists_bounded_projective_generator_change hG h η
  have hn : 0 < s.σ.chartDegree2 := by
    have := s.σ.two_le
    unfold RectangleRepresentation.chartDegree2
    omega
  have hm : 0 < s.lineDegree η := by cases η <;> simp [WeightedBasisSetup.lineDegree, s.β.d_pos]
  exact hG.le_jump_of_billion_iterates (n := 2 + 120) (by norm_num)
    (PlaneCoordinateData.PolynomialSizeBound.trace_poly_size_le_jump hG hL hn hm hLSpec hxy hT (HasBoundedRationalExpression2.mono hu (hG.of_le2 2 le_rfl)) hreg)

omit hs in
theorem ChartExpressionBounds.trace_poly_prod_pow_size_le (η : s.LineIndex) {κ : Type} [Fintype κ] (hκ : Nat.card κ ≤ b) {u : κ → X.K}
    (hu : ∀ a, C.HasBoundedChartExpression J (s.lineChart η) b (u a)) (hreg : ∀ a, (C.eventual_base_mem η).IsIntegralOverParameter (u a)) {γ : κ → ℕ}
    (hγ : ∀ a, γ a ≤ b) : (scaledHeightSize X.F J).doubleCoverPoly.size ((C.eventual_base_mem η).tracePoly (∏ a, u a ^ γ a)) ≤ jump2^[2] G b := by
  have hH := hG.jump_iterate_step_bounded 1
  have hu1 : ∀ a, C.HasBoundedChartExpression J (s.lineChart η) ((jump2^[1] G)^[1] b) (u a ^ γ a) :=
    fun a => HasBoundedRationalExpression2.pow hH (i := 0) (hu a) (hγ a)
  have hp : C.HasBoundedChartExpression J (s.lineChart η) ((jump2^[1] G)^[2] b) (∏ a, u a ^ γ a) :=
    HasBoundedRationalExpression2.abelianProd hH (i := 1) (hH.card_univ_le_iterate (hH.of_le2 1 hκ)) fun a _ => hu1 a
  have hIntProd : (C.eventual_base_mem η).IsIntegralOverParameter (∏ a, u a ^ γ a) := IsIntegral.prod _ fun a _ => (hreg a).pow _
  exact hG.le_next_jump_of_billion_iterates (k := 1) (n := 3) (by norm_num) (hG.le_succ_iterate_of_le_jump_level (k := 1) (l := 1) (i := 2) le_rfl
    (ChartExpressionBounds.trace_poly_size_le_jump hG (h.mono (hH.of_le2 2 le_rfl)) η hp hIntProd))

theorem ChartExpressionBounds.char_poly_size_le_double_jump (η : s.LineIndex) {u : X.K} (hu : C.HasBoundedChartExpression J (s.lineChart η) b u)
    (hreg : (C.eventual_base_mem η).IsIntegralOverParameter u) : (scaledHeightSize X.F J).bivariatePolySize.size ((C.eventual_base_mem η).charPoly u) ≤ jump2^[2] G b := by
  have hH := hG.jump_iterate_step_bounded 1
  have hDegEq : (C.eventual_base_mem η).degree3 = s.σ.chartDegree2 * s.lineDegree η := C.finrank_adjoin_line_coord η
  have hD : (C.eventual_base_mem η).degree3 ≤ (jump2^[1] G)^[4] b := by
    rw [hDegEq]
    exact hH.val_prod_le_add (hs.model.plane_degree_le_iterate hH (i := 0)) (hH.up (hs.lineDegree_le_iterate hH (i := 0) η) (by norm_num))
  have hSizeBound : ∀ j < (C.eventual_base_mem η).degree3,
      (scaledHeightSize X.F J).doubleCoverPoly.size ((C.eventual_base_mem η).tracePoly (u ^ (j + 1))) ≤ (jump2^[1] G)^[6] b := by
    intro j hj
    have hp : C.HasBoundedChartExpression J (s.lineChart η) ((jump2^[1] G)^[5] b) (u ^ (j + 1)) :=
      HasBoundedRationalExpression2.pow hH (i := 4) (HasBoundedRationalExpression2.mono hu (hH.of_le2 4 le_rfl)) (le_trans (by omega) hD)
    exact hG.le_succ_iterate_of_le_jump_level (k := 1) (l := 1) (i := 5) le_rfl
      (ChartExpressionBounds.trace_poly_size_le_jump hG (h.mono (hH.of_le2 5 le_rfl)) η hp (hreg.pow _))
  exact hG.le_next_jump_of_billion_iterates (k := 1) (n := 7) (by norm_num) (hG.le_succ_iterate_of_le_jump_level (k := 1) (l := 1) (i := 6) le_rfl
    (Frame.IsIntegralOverParameter.char_poly_size_le_double_jump hG hreg (hD.trans (hH.up le_rfl (by norm_num))) hSizeBound))

end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
