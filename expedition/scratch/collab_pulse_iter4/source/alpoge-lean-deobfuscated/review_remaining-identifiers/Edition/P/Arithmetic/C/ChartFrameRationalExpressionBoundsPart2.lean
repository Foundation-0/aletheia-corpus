/- Reading edition
Combines chart transition, line coordinate, and multiplier estimates to bound rational
expressions for trivialized sections and extended frame values in every chart.
-/

module
public import P.Arithmetic.C.ChartFrameRationalExpressionBounds
import P.Arithmetic.B.BoundedRationalExpressionClosure
import P.Arithmetic.D.DerivativeOfBoundedRationalExpressions

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace ChartFrameData

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} {C : ChartFrameData la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}
  (hG : Good G) (hs : s.PolynomialSizeBound b) (h : C.ChartExpressionBounds J b)
include hG hs h

omit hs h in
private theorem iterate_le_iterated_jump {x n k : ℕ} (hn : n ≤ 10 ^ 9) (hk : 1 ≤ k) (hx : x ≤ G^[n] b) :
    x ≤ jump2^[k] G b :=
  hG.le_jump_iterate_of_le_count (k := 1) (hG.le_jump_of_billion_iterates hn hx) hk

omit hs in
private theorem rational_bound_change_chart {c : s.σ.Γ} {w : X.K} {i : ℕ} (hw : C.HasBoundedChartExpression J c (G^[i] b) w) (c' : s.σ.Γ) :
    C.HasBoundedChartExpression J c' (G^[i + 11] b) w :=
  HasBoundedRationalExpression2.trans hG hw ((h.chartX3 c' c).mono (hG.of_le2 i le_rfl)) ((h.chartY3 c' c).mono (hG.of_le2 i le_rfl))

omit hs in
private theorem polarHom_rational_bound (c c' : s.σ.Γ) : C.HasBoundedChartExpression J c (G^[14] b) (C.chartDerivative2 c') :=
  HasBoundedRationalExpression2.aevalAeval2 hG (i := 4) ((h.chartX3 c c').mono (hG.of_le2 4 le_rfl))
    ((h.chartY3 c c').mono (hG.of_le2 4 le_rfl)) ((scaledHeightSize X.F J).doubleCoverPoly.size_derivative_le_iterate hG (i := 0) (h.equation2 c'))

omit hs in
theorem ChartExpressionBounds.chartDerivative2 (c c' : s.σ.Γ) : C.HasBoundedChartExpression J c (jump2 G b) (C.chartDerivative2 c') :=
  (polarHom_rational_bound hG h c c').mono (iterate_le_iterated_jump hG (k := 1) (by norm_num) le_rfl le_rfl)

omit hs in
private theorem line_coordinate_rational_bound (c : s.σ.Γ) (η : s.LineIndex) : C.HasBoundedChartExpression J c (G^[7] b) (C.lineParameter2 η) := by
  rcases η with c' | v
  · exact (h.chartX3 c c').mono (hG.of_le2 7 le_rfl)
  · have hπ : C.HasBoundedChartExpression J c (G^[5] b) (aeval (C.chartX3 s.σ.baseChart) C.π) :=
      HasBoundedRationalExpression2.aeval hG (i := 0) (h.chartX3 c _) h.poly
    have ha : (scaledHeightSize X.F J).size (C.a v.1.2.1) ≤ G^[5] b := hG.of_le2 5 (h.value _)
    have hd : (scaledHeightSize X.F J).size (C.a v.1.2.2 - C.a v.1.2.1) ≤ G^[6] b :=
      hG.up ((scaledHeightSize X.F J).scheme_sub_le_sum_pair hG (i := 0) (h.value _) (h.value _)) (by omega)
    exact HasBoundedRationalExpression2.isBetweenAt_of_affine hG (HasBoundedRationalExpression2.sub2 hG hπ (HasBoundedRationalExpression2.const ha)) (HasBoundedRationalExpression2.const hd)

private theorem line_multiplier_rational_bound (c : s.σ.Γ) (η : s.LineIndex) : C.HasBoundedChartExpression J c (G^[15] b) (C.lineMultiplier η) := by
  rcases η with c' | v
  · exact HasBoundedRationalExpression2.pow hG (polarHom_rational_bound hG h c c') (hG.up (hs.model.plane_degree_le_iterate hG (i := 0)) (by omega))
  · have hr : ∀ q, (scaledHeightSize X.F J).size (Difference.differenceRatio C.a q) ≤ G^[2] b := fun q => by
      unfold Difference.differenceRatio
      exact (scaled_height_size_div_le _ _).trans (hG.val_add_le ((scaledHeightSize X.F J).scheme_sub_le_sum_pair hG (i := 0) (h.value _) (h.value _))
        ((scaledHeightSize X.F J).scheme_sub_le_sum_pair hG (i := 0) (h.value _) (h.value _)))
    have hp := (scaledHeightSize X.F J).indexed_polynomial_size_le hG (hG.up (hG.natCard_fin_le_iterate (i := 0) hs.branch.values) (by omega)) hr v
    exact (HasBoundedRationalExpression2.aeval hG (i := 7) (line_coordinate_rational_bound hG h c (.inr v)) hp).mono (hG.up le_rfl (by omega))

private theorem trivialization_rational_bound (c : s.σ.Γ) (η : s.LineIndex) {k : ℕ} (hk : k ≤ G^[5] b) {t : X.K}
    (ht : X.BoundedSectionRepresentation J e (la s.σ.baseChart) k (G^[5] b) t) : C.HasBoundedChartExpression J c (G^[55] b) ((C.eventual_base_mem η).triv k t) := by
  have hE : (scaledHeightSize X.F J).bivariatePolySize.size (C.G s.σ.baseChart) ≤ G^[15] b := hG.of_le2 15 (h.equation2 _)
  have hr := (C.localCharts s.σ.baseChart).plane_model.bounded_expr_derivative hG hE (derivativeWrt X.F X.x)
    ((line_coordinate_rational_bound hG h s.σ.baseChart η).mono (hG.up le_rfl (by omega)))
  have hk' : k ≤ G^[41] b := hG.up hk (by omega)
  have hM : C.HasBoundedChartExpression J s.σ.baseChart (G^[41] b) (C.lineMultiplier η) :=
    (line_multiplier_rational_bound hG hs h s.σ.baseChart η).mono (hG.up le_rfl (by omega))
  have hw := HasBoundedRationalExpression2.mul hG (i := 43)
    (HasBoundedRationalExpression2.mul hG (i := 42) (ht.small.mono (hG.up le_rfl (by omega))) (HasBoundedRationalExpression2.pow hG hM hk'))
    ((HasBoundedRationalExpression2.pow hG (HasBoundedRationalExpression2.inv2 hr) hk').mono (hG.up le_rfl (by omega)))
  have heq : (C.eventual_base_mem η).triv k t = t / derivativeWrt X.F X.x (C.chartX3 s.σ.baseChart) ^ k * C.lineMultiplier η ^ k *
      (derivativeWrt X.F X.x (C.lineParameter2 η) / derivativeWrt X.F X.x (C.chartX3 s.σ.baseChart))⁻¹ ^ k := by
    obtain ⟨h1, h2⟩ := C.line_differential_reciprocal η
    have h0 := (C.localCharts s.σ.baseChart).ne_zero_of_ne_zero.2.2
    have hq := right_ne_zero_of_mul_eq_one h2
    have hT := eq_inv_of_mul_eq_one_left h2
    simp only [Frame.triv_apply, ChartFrameData.eventual_base_mem]
    rw [hT]
    field_simp
    ring
  rw [heq]
  exact rational_bound_change_chart hG h (i := 44) hw c

theorem ChartExpressionBounds.triv (c : s.σ.Γ) (η : s.LineIndex) {k : ℕ} (hk : k ≤ b) {t : X.K}
    (ht : X.BoundedSectionRepresentation J e (la s.σ.baseChart) k b t) : C.HasBoundedChartExpression J c (jump2^[3] G b) ((C.eventual_base_mem η).triv k t) :=
  (trivialization_rational_bound hG hs h c η (hG.of_le2 5 hk) (ht.mono (hG.of_le2 5 le_rfl))).mono
    (iterate_le_iterated_jump hG (k := 3) (by norm_num) (by norm_num) le_rfl)

theorem ChartExpressionBounds.extendedFrameValues (c : s.σ.Γ) (η : s.LineIndex) {f : WeightedBasisIndex s.σ.g → X.K}
    (hf : ∀ a, X.BoundedSectionRepresentation J e (la s.σ.baseChart) a.1.1 b (f a)) (a : ExtendedBasisIndex s.σ.g) :
    C.HasBoundedChartExpression J c (jump2^[4] G b) (C.extendedFrameValues f η a) := by
  refine HasBoundedRationalExpression2.mono ?_ (iterate_le_iterated_jump hG (n := 55) (k := 4) (by norm_num) (by norm_num) le_rfl)
  rcases a with a | _ | _
  · exact trivialization_rational_bound hG hs h c η (index_le_iterate2 hG (i := 0) hs.model.genus2 a.1) ((hf a).mono (hG.of_le2 5 le_rfl))
  · exact (h.chartY3 c _).mono (hG.of_le2 55 le_rfl)
  · exact (line_multiplier_rational_bound hG hs h c η).mono (hG.up le_rfl (by omega))

end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
