/- Reading edition
Proves that the quotient of derivations d w / d x of a bounded rational expression in
plane-model coordinates x, y is again a bounded rational expression, using a chain rule
for bivariate polynomials.
-/

module
public import P.Arithmetic.B.BoundedRationalExpressionArithmetic
public import P.Arithmetic.B.BivariatePolynomialGrowthBounds
public import P.Arithmetic.P.PlaneModelsAndSeparatingParameters
public import P.Arithmetic.B.BivariateCurveDerivationRules

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta NumberField Polynomial
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {E : F[X][Y]}
  (hE : IsPlaneModel x y E) (hSizeLe28 : (scaledHeightSize F J).bivariatePolySize.size E ≤ G^[i] b)
include hG hE hSizeLe28

omit hG hE hSizeLe28 in
private theorem bounded_expr_dx_div_dx (d : Derivation F K K) (n : ℕ) :
    HasBoundedRationalExpression2 F J x y n (d x / d x) := by
  by_cases h0 : d x = 0
  · rw [h0, div_zero]
    exact HasBoundedRationalExpression2.topPath
  · rw [div_self h0]
    exact HasBoundedRationalExpression2.one2

omit hG hE hSizeLe28 [NumberField F] in
private theorem derivation_div_chain_rule (d : Derivation F K K) (R : F[X][Y]) :
    d (aevalAeval x y R) / d x =
      aevalAeval x y (partialX2 R) * (d x / d x) + aevalAeval x y (derivative R) * (d y / d x) := by
  rw [derivation_aevalAeval, add_div, mul_div_assoc, mul_div_assoc]

omit hE hSizeLe28 in
private theorem bounded_expr_derivative_of_poly (d : Derivation F K K) {j : ℕ} {R : F[X][Y]}
    (hR : (scaledHeightSize F J).bivariatePolySize.size R ≤ G^[j] b) (hy : HasBoundedRationalExpression2 F J x y (G^[j + 18] b) (d y / d x)) :
    HasBoundedRationalExpression2 F J x y (G^[j + 20] b) (d (aevalAeval x y R) / d x) := by
  rw [derivation_div_chain_rule]
  have hRPartialBound : HasBoundedRationalExpression2 F J x y (G^[j + 18] b) (aevalAeval x y (partialX2 R)) :=
    HasBoundedRationalExpression2.eval (hG.up ((scaledHeightSize F J).partial_x_size_le hG hR) (by omega))
  have hRDerivativeBound : HasBoundedRationalExpression2 F J x y (G^[j + 18] b) (aevalAeval x y (derivative R)) :=
    HasBoundedRationalExpression2.eval (hG.up ((scaledHeightSize F J).doubleCoverPoly.size_derivative_le_iterate hG hR) (by omega))
  exact HasBoundedRationalExpression2.add hG (HasBoundedRationalExpression2.mul hG hRPartialBound (bounded_expr_dx_div_dx d _))
    (HasBoundedRationalExpression2.mul hG hRDerivativeBound hy)

theorem IsPlaneModel.bounded_expr_derivative (d : Derivation F K K) {w : K}
    (hw : HasBoundedRationalExpression2 F J x y (G^[i] b) w) : HasBoundedRationalExpression2 F J x y (G^[i + 26] b) (d w / d x) := by
  have hEvalDerivativeENeZero : aevalAeval x y (derivative E) ≠ 0 := fun h0 => by
    have hd := hE.eq_zero_of_degree_lt_of_eval_zero (by
      rw [← degree_eq_natDegree hE.monic.ne_zero]
      exact degree_derivative_lt hE.monic.ne_zero) h0
    exact hE.nat_degree_pos.ne' (derivative_eq_zero.1 hd)
  have hdy : d y / d x = -(aevalAeval x y (partialX2 E) / aevalAeval x y (derivative E)) * (d x / d x) := by
    have hc := derivation_aevalAeval d x y E
    rw [hE.aeval_eq_zero, map_zero] at hc
    have h2 : aevalAeval x y (derivative E) * (aevalAeval x y (partialX2 E) / aevalAeval x y (derivative E)) =
        aevalAeval x y (partialX2 E) := mul_div_cancel₀ _ hEvalDerivativeENeZero
    have h3 : d y = -(aevalAeval x y (partialX2 E) / aevalAeval x y (derivative E)) * d x := by
      apply mul_left_cancel₀ hEvalDerivativeENeZero
      linear_combination (-1 : K) * hc + d x * h2
    rw [h3, mul_div_assoc]
  have hEPartialBound : HasBoundedRationalExpression2 F J x y (G^[i + 16] b) (aevalAeval x y (partialX2 E)) :=
    HasBoundedRationalExpression2.eval ((scaledHeightSize F J).partial_x_size_le hG hSizeLe28)
  have hDerivativeBound3 : HasBoundedRationalExpression2 F J x y (G^[i + 16] b) (aevalAeval x y (derivative E)) :=
    HasBoundedRationalExpression2.eval (hG.up ((scaledHeightSize F J).doubleCoverPoly.size_derivative_le_iterate hG hSizeLe28) (by omega))
  have hy : HasBoundedRationalExpression2 F J x y (G^[i + 18] b) (d y / d x) := by
    rw [hdy]
    exact HasBoundedRationalExpression2.mul hG (HasBoundedRationalExpression2.neg2 (HasBoundedRationalExpression2.isBetweenAt_of_affine hG hEPartialBound hDerivativeBound3))
      (bounded_expr_dx_div_dx d _)
  obtain ⟨P, Q, hP, hQ, hDenomNeZero, hQuotientRepr⟩ := hw
  have hw' : HasBoundedRationalExpression2 F J x y (G^[i] b) w := ⟨P, Q, hP, hQ, hDenomNeZero, hQuotientRepr⟩
  have hdP := bounded_expr_derivative_of_poly hG d hP hy
  have hQDerivativeBound := bounded_expr_derivative_of_poly hG d hQ hy
  have hQuotientRule : d w / d x = (d (aevalAeval x y P) / d x - w * (d (aevalAeval x y Q) / d x)) / aevalAeval x y Q := by
    rw [eq_div_iff hDenomNeZero, ← hQuotientRepr, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [hQuotientRule]
  have hsub := HasBoundedRationalExpression2.sub2 hG (hdP.up hG (j := i + 21) (by omega)) (HasBoundedRationalExpression2.mul hG (hw'.up hG (j := i + 20) (by omega)) hQDerivativeBound)
  have hQs : HasBoundedRationalExpression2 F J x y (G^[i] b) (aevalAeval x y Q) := HasBoundedRationalExpression2.eval hQ
  exact (HasBoundedRationalExpression2.isBetweenAt_of_affine hG (hsub.up hG (j := i + 22) (by omega)) (hQs.up hG (by omega))).up hG (by omega)

end ArithmeticCore.FrobeniusProjectiveFiltration
