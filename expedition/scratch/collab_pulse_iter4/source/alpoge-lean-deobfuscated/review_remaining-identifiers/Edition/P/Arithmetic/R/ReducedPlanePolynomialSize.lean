/- Reading edition
Bounds the scaled size of a polynomial of reduced Y-degree from the plane equation size
and a bounded rational expression for its evaluation.
-/

module
public import P.Arithmetic.P.PolynomialOperationSizeBounds
public import P.Arithmetic.B.BoundedRationalBasisRepresentations
public import P.Arithmetic.H.HeightControlledPolynomialDescent

@[expose] public section

noncomputable section

open NumberField Polynomial
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : Good G)
  {i b : ℕ}
include hG

theorem IsPlaneModel.size_le_of_bounded_eval_of_degree_lt {x y : K} {E N : F[X][Y]} (h : IsPlaneModel x y E)
    (hE : (scaledHeightSize F J).bivariatePolySize.size E ≤ G^[i] b) (hN : N.degree < E.natDegree)
    (hu : HasBoundedRationalExpression2 F J x y (G^[i] b) (aevalAeval x y N)) :
    (scaledHeightSize F J).bivariatePolySize.size N ≤ G^[i + 60] b := by
  obtain ⟨P, Q, hP, hQ, hPQRel, hPQ⟩ := hu
  have := h.finite_dimensional
  have hEDeg : E.natDegree ≤ G^[i] b := (scaledHeightSize F J).doubleCoverPoly.natDegree_le2 hG hE
  have hQDeg : Q.natDegree ≤ G^[i] b := (scaledHeightSize F J).doubleCoverPoly.natDegree_le2 hG hQ
  obtain ⟨u, v, -, -, huv, -, hUV⟩ := (scaledHeightSize F J).doubleCoverPoly.exists_bezout_size_le hG hE hQ hEDeg hQDeg le_rfl le_rfl
    (Or.inl h.nat_degree_pos.ne')
  have hr0 : resultant E Q E.natDegree Q.natDegree ≠ 0 := by
    intro h0
    have hn := h.aeval_resultant_eq_norm Q le_rfl
    rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hn
    exact hPQRel hn
  have key : N * C (resultant E Q E.natDegree Q.natDegree) = (P * v) %ₘ E := by
    refine sub_eq_zero.1 (h.eq_zero_of_degree_lt_of_eval_zero ?_ ?_)
    · refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul_C hr0]
        exact hN
      · exact (degree_modByMonic_lt _ h.monic).trans_eq (degree_eq_natDegree h.monic.ne_zero)
    · have hAevalZero := h.aeval_eq_zero
      have hB := congrArg (aevalAeval x y) huv
      have hStep73 := congrArg (aevalAeval x y) (modByMonic_add_div (P * v) E)
      simp only [map_add, map_mul, map_sub, hAevalZero, zero_mul, add_zero, zero_add] at hB hStep73 ⊢
      linear_combination (-(aevalAeval x y N)) * hB + (aevalAeval x y v) * hPQ - hStep73
  have hSizePV : (scaledHeightSize F J).bivariatePolySize.size (P * v) ≤ G^[i + 10] b :=
    (scaledHeightSize F J).bivariatePolySize.val_prod_le_add hG (hG.up hP (by omega)) hUV
  have hStep73 : (scaledHeightSize F J).bivariatePolySize.size ((P * v) %ₘ E) ≤ G^[i + 18] b :=
    (scaledHeightSize F J).doubleCoverPoly.mod_by_monic_size_le hG hSizePV (hG.up hE (by omega))
  have hres : (scaledHeightSize F J).doubleCoverPoly.size (resultant E Q E.natDegree Q.natDegree) ≤ G^[i + 5] b :=
    (scaledHeightSize F J).doubleCoverPoly.resultant_size_le2 hG hE hQ hEDeg hQDeg
  have hCoeffSize : ∀ j, (scaledHeightSize F J).doubleCoverPoly.size (N.coeff j) ≤ G^[i + 35] b := fun j => by
    have hc := (scaledHeightSize F J).doubleCoverPoly.size_coeff_le_iterate hG hStep73 j
    have hj : N.coeff j * resultant E Q E.natDegree Q.natDegree = ((P * v) %ₘ E).coeff j := by
      rw [← key, coeff_mul_C]
    exact div_size_le hG hr0 hj hc (hG.up hres (by omega))
  have hNDeg : N.natDegree ≤ G^[i + 35] b :=
    hG.up ((natDegree_le_of_degree_le hN.le).trans hEDeg) (by omega)
  exact hG.up ((scaledHeightSize F J).doubleCoverPoly.polySize_le_of_degree_coeff_bound hG hNDeg hCoeffSize) (by omega)

end ArithmeticCore.FrobeniusProjectiveFiltration
