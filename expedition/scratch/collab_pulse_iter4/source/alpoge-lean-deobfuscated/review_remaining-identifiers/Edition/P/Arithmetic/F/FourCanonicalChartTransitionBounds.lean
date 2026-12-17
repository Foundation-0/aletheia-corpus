/- Reading edition
Bounds rational expressions for normalized basis elements, ratios of linear forms and
coordinates of other charts in a fixed four-canonical plane chart.
-/

module
public import P.Arithmetic.F.FourCanonicalPlaneEquationSize
public import P.Arithmetic.B.BoundedRationalExpressionArithmetic

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta NumberField Polynomial coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace Datum3

variable {g d c : ℕ} {X : Datum3 g d} {J : ℝ} {e : Fin (gridDimension g d) → X.K}
  {la : Fin 3 → Fin (gridDimension g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

private theorem excess_complexity_le_iterate (hG : Good G) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) :
    gridDimension g d ≤ G^[i + 4] b := by
  have h₁ : d + 1 ≤ G^[i + 3] b := hG.up (hG.add_one_le_iterate_succ hd) (by omega)
  have h₇ : 7 * (g - 1) ≤ G^[i + 3] b :=
    hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i) (by norm_num)) (hG.scheme_sub_le_sum_pair (hG.up hgb (by omega)))
  show (d + 1) * (7 * (g - 1)) ≤ G^[i + 4] b
  exact hG.val_prod_le_add h₁ h₇

variable (hG : Good G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.IsHeightBoundedBasis J e)
  (hE : X.IsFourCanonicalChart e la E)
include hG hg hgb hd hc he hE

theorem IsFourCanonicalChart.bounded_basis_div_chart_denominator (a : Fin (gridDimension g d)) :
    HasBoundedRationalExpression2 X.F J (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (G^[i + 70] b)
      (e a / evalLinearTriple e la 0) := by
  have hs0 : evalLinearTriple e la 0 ≠ 0 := hE.ne_zero_of_ne_zero.1
  have hEMem : e a ∈ X.indexedComponent 4 := he.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨A, hAMem, hASize, hA⟩ := hE.exists_bounded_numerator_for_section hg hEMem
  have hTotalDeg : TotalDegreeLE (8 * g - 8) E := hE.total_degree_le hg
  have hDegNe : 8 * g - 8 ≠ 0 := by omega
  have hEightGLeIterate : 8 * g ≤ G^[i + 3] b := hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (by norm_num)) (hG.up hgb (by omega))
  have hn : 8 * g - 8 ≤ G^[i + 3] b := hG.scheme_sub_le_sum_pair hEightGLeIterate
  have hSizeLe : (scaledHeightSize X.F J).bivariatePolySize.size E ≤ G^[i + 30] b := IsFourCanonicalChart.lower_bound_projectiveStarNorm_hat_sq hG hg hgb hd hc he hE
  have hD : (scaledHeightSize X.F J).bivariatePolySize.size (derivative E) ≤ G^[i + 30 + 4] b :=
    (scaledHeightSize X.F J).doubleCoverPoly.size_derivative_le_iterate hG hSizeLe
  have hBlockPrev : HasBoundedHomogeneousExpansion X.F J e (8 * g - 8 - 1) (G^[i + 34 + 10] b)
      (homogeneousEval4 (8 * g - 8 - 1) (derivative E) (evalLinearTriple e la 0) (evalLinearTriple e la 1) (evalLinearTriple e la 2)) :=
    homogenized_poly_has_bounded_expansion (i := i + 34) hG (hG.up hc (by omega)) (hG.up ((Nat.sub_le _ _).trans hn) (by omega)) hD
  have hBlockStep : HasBoundedHomogeneousExpansion X.F J e (8 * g - 8) (G^[i + 44] b)
      (homogeneousEval4 (8 * g - 8) A (evalLinearTriple e la 0) (evalLinearTriple e la 1) (evalLinearTriple e la 2)) := by
    have hm := (HasBoundedHomogeneousExpansion.final_consequence (F := X.F) (J := J) (e := e) (n := 0) a).mul hBlockPrev
    rw [zero_add, show 1 + (8 * g - 8 - 1) = 8 * g - 8 by omega] at hm
    convert hm using 1
    simp only [chartX, chartY] at hA
    rw [hASize.homogeneous_eval_eq_pow_mul_aeval_aeval hs0, hTotalDeg.derivative2.homogeneous_eval_eq_pow_mul_aeval_aeval hs0, ← hA, ← pow_sub_one_mul hDegNe]
    field_simp
  have hAs : (scaledHeightSize X.F J).bivariatePolySize.size A ≤ G^[i + 44 + 20] b :=
    IsFourCanonicalChart.size_le_of_bounded_expansion (i := i + 44) hG hg (hG.up hgb (by omega)) (hG.up hd (by omega))
      (hG.up hc (by omega)) he hE hAMem hASize hBlockStep
  exact ⟨A, derivative E, hG.up hAs (by omega), hG.up hD (by omega), hE.ne_zero_of_ne_zero.2.1, hA⟩

theorem IsFourCanonicalChart.bounded_linear_form_ratio {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (l l' : Fin (gridDimension g d) → Fin (c' + 1)) :
    HasBoundedRationalExpression2 X.F J (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (G^[i + 74] b)
      (evalLinearForm e l / evalLinearForm e l') := by
  have hs0 : evalLinearTriple e la 0 ≠ 0 := hE.ne_zero_of_ne_zero.1
  have hcard : (Finset.univ : Finset (Fin (gridDimension g d))).card ≤ G^[i + 71] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up (excess_complexity_le_iterate hG hgb hd) (by omega)
  have hw : ∀ l'' : Fin (gridDimension g d) → Fin (c' + 1),
      HasBoundedRationalExpression2 X.F J (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (G^[i + 71 + 1] b)
        (evalLinearForm e l'' / evalLinearTriple e la 0) := by
    intro l''
    have hsum : evalLinearForm e l'' / evalLinearTriple e la 0 = ∑ a, ((l'' a : ℕ) : X.K) * (e a / evalLinearTriple e la 0) := by
      simp only [evalLinearForm, Finset.sum_div, mul_div_assoc]
    rw [hsum]
    refine HasBoundedRationalExpression2.sum2 hG hcard fun a _ => ?_
    have hl : ((l'' a : ℕ)) ≤ G^[i + 70] b :=
      hG.up ((Nat.lt_succ_iff.mp (l'' a).isLt).trans hc') (by omega)
    exact HasBoundedRationalExpression2.mul hG (HasBoundedRationalExpression2.natCast hl)
      (IsFourCanonicalChart.bounded_basis_div_chart_denominator hG hg hgb hd hc he hE a)
  rw [← div_div_div_cancel_right₀ hs0 (evalLinearForm e l) (evalLinearForm e l')]
  exact HasBoundedRationalExpression2.up hG (HasBoundedRationalExpression2.isBetweenAt_of_affine hG (hw l) (hw l')) (by omega)

theorem IsFourCanonicalChart.bounded_chart_x {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (gridDimension g d) → Fin (c' + 1)) :
    HasBoundedRationalExpression2 X.F J (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (G^[i + 74] b)
      (chartX (evalLinearTriple e la')) :=
  IsFourCanonicalChart.bounded_linear_form_ratio hG hg hgb hd hc he hE hc' (la' 1) (la' 0)

theorem IsFourCanonicalChart.bounded_chart_y {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (gridDimension g d) → Fin (c' + 1)) :
    HasBoundedRationalExpression2 X.F J (chartX (evalLinearTriple e la)) (chartY (evalLinearTriple e la)) (G^[i + 74] b)
      (chartY (evalLinearTriple e la')) :=
  IsFourCanonicalChart.bounded_linear_form_ratio hG hg hgb hd hc he hE hc' (la' 2) (la' 0)

end Datum3

end ArithmeticCore.FrobeniusProjectiveFiltration
