/- Reading edition
For two separating plane charts, characterizes good reduction at a place through the
scaled derivative equaling one, and shows a resultant cofactor has expected degree, is
nonzero, and is coprime to the discriminant.
-/

module
public import P.Arithmetic.N.NormPolynomialValuesAndPoleDegrees
public import P.Arithmetic.C.ChartPoleDivisorsAndDerivativeSections
public import P.Arithmetic.P.PlaneModelResultantsAndNorms

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [hasGraphSizeBound k L] {A : Divisor3 k L} {s s' : Fin 3 → L}
  {G G' : k[X][Y]} {n : ℕ}

theorem IsSeparatingPlaneChart.scaled_derivative_eq_one_iff_good (h : IsSeparatingPlaneChart A s G) (h' : IsSeparatingPlaneChart A s' G')
    (hn : G.natDegree = n) {P : Place2 k L} (hP : P.1 (chartX s) ≤ 1) :
    P.1 (scaledPlaneDerivative s' G' / s 0 ^ n) = 1 ↔ IsRegularChartAt (chartX s') (chartY s') G' P := by
  have hn' : G'.natDegree = n := by
    have e := h.natDegree_eq3
    have e' := h'.natDegree_eq3
    omega
  have hx : P.1 (s 0) = WithZero.exp (A P) := (h.valuation_le_one_iff_nonvanishing P).1 hP
  rw [← h'.nonvanishing_iff_good_reduction, AttainsDivisorBound, hn', map_div₀, map_pow, hx,
    div_eq_one_iff_eq (pow_ne_zero _ WithZero.exp_ne_zero), ← WithZero.exp_nsmul]
  simp only [Finsupp.smul_apply, natCast_zsmul]

theorem IsSeparatingPlaneChart.resultant_cofactor_coprime (h : IsSeparatingPlaneChart A s G) (h' : IsSeparatingPlaneChart A s' G') (hn : G.natDegree = n)
    (hGoodRed3 : ∀ P : Place2 k L, (P.1 (chartX s) ≤ 1 ∧ P.1 (aeval (chartX s) (derivativeResultant2 n G)) = 1) ∨
      IsRegularChartAt (chartX s') (chartY s') G' P) {N : k[X][Y]} (hN : N.natDegree ≤ n)
    (hNorm15 : scaledPlaneDerivative s' G' / s 0 ^ n * aevalAeval (chartX s) (chartY s) (derivative G) =
      aevalAeval (chartX s) (chartY s) N) {c : k[X]} (hc : c * derivativeResultant2 n G = resultant G N n n) :
    c ≠ 0 ∧ c.natDegree = n * n ∧ IsCoprime c (derivativeResultant2 n G) := by
  set x := chartX s
  set y := chartY s
  set u := scaledPlaneDerivative s' G' / s 0 ^ n
  have hG := h.isPlaneModel
  have hsep := h.is_separating_parameter2
  have := hG.finite_dimensional
  have hn' : G'.natDegree = n := by
    have e := h.natDegree_eq3
    have e' := h'.natDegree_eq3
    omega
  have hgy : aevalAeval x y (derivative G) ≠ 0 := hG.derivative_ne_zero_iff_separating.2 hsep
  have e1 := hG.aeval_resultant_eq_norm (derivative G) (m := n - 1)
    (by rw [← hn]; exact natDegree_derivative_le G)
  have e2 := hG.aeval_resultant_eq_norm N hN
  rw [hn] at e1 e2
  have hnorm : Algebra.norm k⟮x⟯ u = aeval (AdjoinSimple.gen k x) c := by
    have e := congrArg (Algebra.norm k⟮x⟯) hNorm15
    rw [map_mul, ← e2, ← hc, map_mul, derivativeResultant2, e1] at e
    exact (mul_right_cancel₀ (Algebra.norm_ne_zero_iff.2 hgy) e)
  have hAbsPow : ∀ Q : Place2 k L, 1 < Q.1 x → Q.1 u = Q.1 x ^ n := by
    intro Q hQ
    have hReduction57 := (hGoodRed3 Q).resolve_left fun hh => absurd hh.1 (not_le.2 hQ)
    have hex := (h'.nonvanishing_iff_good_reduction Q).2 hReduction57
    have hs0 : ¬ AttainsDivisorBound A (s 0) Q := fun hh => absurd ((h.valuation_le_one_iff_nonvanishing Q).2 hh) (not_le.2 hQ)
    have hs1 := (h.free Q).resolve_left hs0
    have hex' : Q.1 (scaledPlaneDerivative s' G') = WithZero.exp (A Q) ^ n := by
      rw [← WithZero.exp_nsmul, ← natCast_zsmul, ← hn', ← Finsupp.smul_apply]
      exact hex
    rw [AttainsDivisorBound] at hs1
    simp only [u, x, chartX, map_div₀, map_pow, hex', hs1, div_pow]
  obtain ⟨hc0, hDeg⟩ := norm_poly_degree_of_pole_growth hsep hnorm hAbsPow
  rw [← hG.natDegree_eq, hn] at hDeg
  refine ⟨hc0, hDeg, ?_⟩
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k c (derivativeResultant2 n G)).2 fun a => ?_
  simp only [coe_aeval_eq_eval]
  by_contra hcon
  push Not at hcon
  obtain ⟨hca, hda⟩ := hcon
  refine norm_poly_eval_ne_zero_of_units hsep hnorm (a := a) (fun Q hQ => ?_) hca
  have hc1 : Q.1 (algebraMap k L a) ≤ 1 := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (Q.2.2 a ha).le
  have hxQ : Q.1 x ≤ 1 := by
    rw [← sub_add_cancel x (algebraMap k L a)]
    exact (Q.1.map_add _ _).trans (max_le hQ.le hc1)
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 (hda : (derivativeResultant2 n G).IsRoot a)
  have hq' : aeval x (derivativeResultant2 n G) = (x - algebraMap k L a) * aeval x q := by
    simpa using congrArg (aeval x) hq
  have hAbsLe : Q.1 (aeval x q) ≤ 1 := by
    simpa using valuation_aevalAeval_le_one Q hxQ
      (valuation_root_le_one_of_monic Q hG.monic hG.aeval_eq_zero hxQ) (C q)
  have hAbsLt : Q.1 (aeval x (derivativeResultant2 n G)) < 1 := by
    rw [hq', map_mul]
    exact (mul_le_of_le_one_right' hAbsLe).trans_lt hQ
  have hReduction57 := (hGoodRed3 Q).resolve_left fun hh => (hh.2 ▸ hAbsLt).ne rfl
  exact (h.scaled_derivative_eq_one_iff_good h' hn hxQ).2 hReduction57

end ArithmeticCore.FrobeniusProjectiveFiltration
