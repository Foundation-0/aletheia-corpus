/- Reading edition
Bounds chart equations, branch data, and rational expressions for coordinate changes in a
bounded family using five iterations of the growth jump.
-/

module
public import P.Arithmetic.B.BoundedRationalBasisRepresentations
public import P.Arithmetic.W.WeightedBasisCombinatorialBounds
public import P.Vojta.C.ComputableGrowthJumps
public import P.Arithmetic.B.BoundedFamilyChartRingClosure
public import P.Arithmetic.C.CoverCertificateReductionData
public import P.Arithmetic.F.FourCanonicalChartTransitionBounds

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace ChartFrameData

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} (C : ChartFrameData la X e) (J : ℝ)

abbrev HasBoundedChartExpression (c : s.σ.Γ) (n : ℕ) (w : X.K) : Prop := HasBoundedRationalExpression2 X.F J (C.chartX3 c) (C.chartY3 c) n w

structure ChartExpressionBounds (n : ℕ) : Prop where
  equation2 : ∀ c, (scaledHeightSize X.F J).bivariatePolySize.size (C.G c) ≤ n
  poly : (scaledHeightSize X.F J).doubleCoverPoly.size C.π ≤ n
  value : ∀ a, (scaledHeightSize X.F J).size (C.a a) ≤ n
  chartX3 : ∀ c c', C.HasBoundedChartExpression J c n (C.chartX3 c')
  chartY3 : ∀ c c', C.HasBoundedChartExpression J c n (C.chartY3 c')
  ratio : ∀ c c' j, C.HasBoundedChartExpression J c n (C.coordinateRatio4 c c' j)

variable {C J}

theorem ChartExpressionBounds.mono {m n : ℕ} (h : C.ChartExpressionBounds J m) (hm : m ≤ n) : C.ChartExpressionBounds J n :=
  ⟨fun c => (h.equation2 c).trans hm, h.poly.trans hm, fun a => (h.value a).trans hm,
    fun c c' => (h.chartX3 c c').mono hm, fun c c' => (h.chartY3 c c').mono hm, fun c c' j => (h.ratio c c' j).mono hm⟩

end ChartFrameData

theorem BoundedDatumFamily.PolynomialSizeBound.chart_frame_bounds_of_family {G : ℕ → ℕ} (hG : Good G) {s : WeightedBasisSetup} {d b : ℕ} {Ω : Type}
    (hs : s.PolynomialSizeBound b) (hd : d ≤ b) {V : BoundedDatumFamily s d Ω} (hV : V.PolynomialSizeBound b) (o : Ω) :
    (V.C o).ChartExpressionBounds (V.J o) (jump2^[5] G b) := by
  have hg : 2 ≤ s.σ.g := s.σ.two_le
  have hgb : s.σ.g ≤ G^[5] b := hG.of_le2 5 hs.model.genus2
  have hdb : d ≤ G^[5] b := hG.of_le2 5 hd
  have hcb : gridCoefficientBound s.σ.g ≤ G^[5] b := eight_mul_degree_fourth_le_iterate hG (i := 0) (hG.of_le2 0 hs.model.genus2)
  have he := V.weight_four_span_and_bound o
  have hIterTransfer : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ jump2^[5] G b := fun n hn hx =>
    hG.le_jump_iterate_of_le_count (k := 1) (hG.le_jump_of_billion_iterates hn hx) (by norm_num)
  have hb : ∀ {x : ℕ}, x ≤ b → x ≤ jump2^[5] G b := fun hx => hG.le_iterated_jump_of_le 5 hx
  have hE := fun c => (V.C o).localCharts c
  refine ⟨fun c => hIterTransfer (5 + 30) (by norm_num) (Datum3.IsFourCanonicalChart.lower_bound_projectiveStarNorm_hat_sq hG hg hgb hdb hcb he (hE c)),
    hb (hV.poly o), fun a => hb (hV.value o a), fun c c' => ?_, fun c c' => ?_, fun c c' j => ?_⟩
  · exact (Datum3.IsFourCanonicalChart.bounded_chart_x hG hg hgb hdb hcb he (hE c) hcb (V.exists_bounded_coeffs_det_ne_zero c')).mono
      (hIterTransfer (5 + 74) (by norm_num) le_rfl)
  · exact (Datum3.IsFourCanonicalChart.bounded_chart_y hG hg hgb hdb hcb he (hE c) hcb (V.exists_bounded_coeffs_det_ne_zero c')).mono
      (hIterTransfer (5 + 74) (by norm_num) le_rfl)
  · exact (Datum3.IsFourCanonicalChart.bounded_linear_form_ratio hG hg hgb hdb hcb he (hE c) hcb (V.exists_bounded_coeffs_det_ne_zero c' j)
      (V.exists_bounded_coeffs_det_ne_zero c 0)).mono (hIterTransfer (5 + 74) (by norm_num) le_rfl)

end ArithmeticCore.FrobeniusProjectiveFiltration
