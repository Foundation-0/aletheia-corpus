/- Reading edition
Under chart frame hypotheses, bounds the size of chart numerators reduced modulo the
equation, and of auxiliary and normalized polynomial data, by iterated jump bounds.
-/

module
public import P.Arithmetic.C.ChartFrameSizeBoundChain
public import P.Arithmetic.P.PolynomialOperationSizeBounds
public import P.Arithmetic.T.TrivialCoefficientSizeAndDegreeBounds
public import P.Arithmetic.C.CoverCertificateArithmeticValidity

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
  {A B : s.σ.Γ} {P : RationalEquationData X.F} (hP : C.IsCoverCertificate A B P)
include hG hs h

theorem ChartExpressionBounds.numerator_mod_equation_size_le {f : WeightedBasisIndex s.σ.g → X.K} {t : ChartBranchData s X.F} (ht : C.CompatibleBranchData f t)
    (hf : ∀ a, X.BoundedSectionRepresentation J e (la s.σ.baseChart) a.1.1 b (f a)) (A : s.σ.Γ) (a : WeightedBasisIndex s.σ.g) :
    (scaledHeightSize X.F J).bivariatePolySize.size (t.chartNumerator A (s.basis a) %ₘ t.equation2 A) ≤ jump2^[4] G b := by
  rw [ht.equation2 A]
  set N := t.chartNumerator A (s.basis a)
  have hu : aevalAeval (C.chartX3 A) (C.chartY3 A) N = (C.eventual_base_mem (.inl A)).triv a.1.1 (f a) := by
    have h1 := ht.chartNumerator A a
    obtain ⟨-, hinv⟩ := C.line_differential_reciprocal (.inl A)
    change _ = f a * (C.chartDerivative2 A ^ s.σ.chartDegree2 * derivativeWrt X.F (C.chartX3 A) X.x) ^ a.1.1
    change derivativeWrt X.F (C.chartX3 A) X.x * derivativeWrt X.F X.x (C.chartX3 A) = 1 at hinv
    calc aevalAeval (C.chartX3 A) (C.chartY3 A) N
        = aevalAeval (C.chartX3 A) (C.chartY3 A) N *
            (derivativeWrt X.F (C.chartX3 A) X.x * derivativeWrt X.F X.x (C.chartX3 A)) ^ a.1.1 := by
          rw [hinv, one_pow, mul_one]
      _ = (aevalAeval (C.chartX3 A) (C.chartY3 A) N * derivativeWrt X.F X.x (C.chartX3 A) ^ a.1.1) *
            derivativeWrt X.F (C.chartX3 A) X.x ^ a.1.1 := by ring
      _ = f a * C.chartDerivative2 A ^ (a.1.1 * s.σ.chartDegree2) * derivativeWrt X.F (C.chartX3 A) X.x ^ a.1.1 := by rw [h1]
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm s.σ.chartDegree2]; ring
  have hk : a.1.1 ≤ G^[5] b := index_le_iterate2 hG (i := 0) hs.model.genus2 a.1
  have hMulLe : b ≤ G^[5] b := hG.le_growth_iterate 5 b
  have hTriv := ChartExpressionBounds.triv hG (hs.mono hMulLe) (h.mono hMulLe) A (.inl A) hk ((hf a).mono hMulLe)
  have hH := hG.jump_iterate_step_bounded 3
  have h5 : G^[5] b ≤ jump2^[3] G b := hG.le_jump_iterate_of_le_count (k := 1) (hG.le_jump_of_billion_iterates (n := 5) (by norm_num) le_rfl) (by norm_num)
  have hmono : jump2^[3] G (G^[5] b) ≤ (jump2^[3] G)^[2] b := by
    exact hH.1 h5
  have hRel : C.HasBoundedChartExpression J A ((jump2^[3] G)^[2] b) (aevalAeval (C.chartX3 A) (C.chartY3 A) N) := by
    rw [hu]
    exact hTriv.mono hmono
  have hWronsk2 := ChartExpressionBounds.size_rep_le_jump hG (h.mono (hH.le_growth_iterate 2 b)) (C.mod_by_monic_represents_eval A N) hRel
  exact hG.le_next_jump_of_billion_iterates (n := 3) (by norm_num) (hG.le_succ_iterate_of_le_jump_level (k := 1) (by norm_num) hWronsk2)

include hP

theorem ChartExpressionBounds.auxiliary_poly_size_le : (scaledHeightSize X.F J).bivariatePolySize.size P.rightPoly3 ≤ jump2^[5] G b := by
  have hH := hG.jump_iterate_step_bounded 4
  have hn : (scaledHeightSize X.F J).doubleCoverPoly.size P.n ≤ (jump2^[4] G)^[1] b :=
    hG.le_jump_iterate_of_le_count (k := 1) (ChartExpressionBounds.size_n_le_jump hG hs h hP) (by norm_num)
  have hpn : (scaledHeightSize X.F J).doubleCoverPoly.size (P.normalizedConstantCoeff ^ s.coverExponent) ≤ (jump2^[4] G)^[1] b :=
    ChartExpressionBounds.size_constCoeff_pow_le_jump_four hG hs h hP
  have hden : (scaledHeightSize X.F J).bivariatePolySize.size P.den ≤ (jump2^[4] G)^[1] b :=
    hG.le_jump_iterate_of_le_count (k := 2) (ChartExpressionBounds.size_den_le_jump_two hG h hP) (by norm_num)
  have hnum : (scaledHeightSize X.F J).bivariatePolySize.size P.num ≤ (jump2^[4] G)^[1] b :=
    hG.le_jump_iterate_of_le_count (k := 2) (ChartExpressionBounds.size_num_le_jump_two hG h hP) (by norm_num)
  have hE : (scaledHeightSize X.F J).bivariatePolySize.size (C.G A) ≤ (jump2^[4] G)^[1] b := hG.le_iterated_jump_of_le 4 (h.equation2 A)
  have hW := (scaledHeightSize X.F J).weighted_curve_operator_size_le hH hE hden hnum
  have hp := (scaledHeightSize X.F J).doubleCoverPoly.val_prod_le_add hH hn hpn
  have hx : HasBoundedRationalExpression2 X.F J (C.chartX3 A) (C.chartY3 A) ((jump2^[4] G)^[1 + 1] b) (C.chartX3 A) :=
    HasBoundedRationalExpression2.left hH
  have ha := HasBoundedRationalExpression2.aeval hH hx hp
  have hw : HasBoundedRationalExpression2 X.F J (C.chartX3 A) (C.chartY3 A) ((jump2^[4] G)^[1 + 20] b)
      (aevalAeval (C.chartX3 A) (C.chartY3 A) (weightedCurveOperator (C.G A) P.den P.num)) :=
    HasBoundedRationalExpression2.eval hW
  have hd := HasBoundedRationalExpression2.isBetweenAt_of_affine hH (HasBoundedRationalExpression2.up hH ha (by norm_num : 1 + 1 + 5 ≤ 1 + 20)) hw
  have hWronsk2 := ChartExpressionBounds.size_rep_le_jump hG (h.mono (hH.le_growth_iterate _ b)) hP.wronskian hd
  exact hG.le_next_jump_of_billion_iterates (n := 1 + 20 + 1 + 1) (by norm_num) (hG.le_succ_iterate_of_le_jump_level (k := 1) (by norm_num) hWronsk2)

theorem ChartExpressionBounds.normalized_poly_size_le (hm : (C.normalizedConstantCoeff2 A B).Monic) : (scaledHeightSize X.F J).doubleCoverPoly.size P.a ≤ jump2^[5] G b := by
  have hH := hG.jump_iterate_step_bounded 4
  have hMonic : (P.normalizedConstantCoeff ^ s.coverExponent).Monic := by
    rw [hP.normalized_constant_coeff_eq]
    exact hm.pow _
  have hn : (scaledHeightSize X.F J).doubleCoverPoly.size P.n ≤ (jump2^[4] G)^[1] b :=
    hG.le_jump_iterate_of_le_count (k := 1) (ChartExpressionBounds.size_n_le_jump hG hs h hP) (by norm_num)
  have hpn : (scaledHeightSize X.F J).doubleCoverPoly.size (P.normalizedConstantCoeff ^ s.coverExponent) ≤ (jump2^[4] G)^[1] b :=
    ChartExpressionBounds.size_constCoeff_pow_le_jump_four hG hs h hP
  exact hG.le_next_jump_of_billion_iterates (n := 1 + 16) (by norm_num) (mod_inverse_size_le hH hMonic hP.degree_lt hP.hCoeffDvd2 hpn hn)

end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
