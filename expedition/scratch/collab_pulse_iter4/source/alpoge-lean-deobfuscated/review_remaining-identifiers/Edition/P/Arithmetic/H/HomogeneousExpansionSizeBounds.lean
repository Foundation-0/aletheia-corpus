/- Reading edition
Shows monomials and homogenized bivariate polynomials in three linear forms have bounded
homogeneous expansions, and conversely that such an expansion in a four-canonical chart
forces a size bound on the polynomial.
-/

module
public import P.Arithmetic.B.BoundedCoordinatesFromHomogeneousExpansions
public import P.Arithmetic.B.BivariatePolynomialGrowthBounds
public import P.Arithmetic.F.FourCanonicalChartDescentAndCover
public import P.Arithmetic.U.UniformPlaneEquationAndCoordinates
import all P.Arithmetic.U.UniformPlaneEquationAndCoordinates

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta NumberField Polynomial coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace Datum3

variable {g d c : ℕ} {X : Datum3 g d} {J : ℝ} {e : Fin (gridDimension g d) → X.K}
  {la : Fin 3 → Fin (gridDimension g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

private theorem monomial_triple_has_bounded_expansion (hG : Good G) (hc : c ≤ G^[i] b) {n k l : ℕ} (hn : n ≤ G^[i] b)
    (hklLe : k + l ≤ n) : HasBoundedHomogeneousExpansion X.F J e n (G^[i + 3] b)
      (evalLinearTriple e la 1 ^ k * evalLinearTriple e la 2 ^ l * evalLinearTriple e la 0 ^ (n - k - l)) := by
  have hEvalTriple : ∀ j : Fin 3, HasBoundedHomogeneousExpansion X.F J e 1 c (evalLinearTriple e la j) := fun j =>
    HasBoundedHomogeneousExpansion.sum_nat_cast_mul (l := fun a => (la j a : ℕ)) fun a => Nat.lt_succ_iff.mp (la j a).isLt
  have h := (((hEvalTriple 1).pow k).mul ((hEvalTriple 2).pow l)).mul ((hEvalTriple 0).pow (n - k - l))
  rw [show k + l + (n - k - l) = n by omega] at h
  refine h.mono ?_
  have h1 : k * c ≤ G^[i + 1] b := hG.val_prod_le_add ((show k ≤ n by omega).trans hn) hc
  have h2 : l * c ≤ G^[i + 1] b := hG.val_prod_le_add ((show l ≤ n by omega).trans hn) hc
  have h3 : (n - k - l) * c ≤ G^[i + 1] b := hG.val_prod_le_add ((show n - k - l ≤ n by omega).trans hn) hc
  exact hG.val_add_le (hG.val_add_le h1 h2) (hG.up h3 (by omega))

theorem homogenized_poly_has_bounded_expansion (hG : Good G) (hc : c ≤ G^[i] b) {n : ℕ} (hn : n ≤ G^[i] b) {q : X.F[X][Y]}
    (hq : (scaledHeightSize X.F J).bivariatePolySize.size q ≤ G^[i] b) :
    HasBoundedHomogeneousExpansion X.F J e n (G^[i + 10] b) (homogeneousEval4 n q (evalLinearTriple e la 0) (evalLinearTriple e la 1) (evalLinearTriple e la 2)) := by
  unfold homogeneousEval4
  have hRangeBound : ∀ l ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (n + 1 - l),
      HasBoundedHomogeneousExpansion X.F J e n (G^[i + 4] b) (algebraMap X.F X.K ((q.coeff l).coeff k) * evalLinearTriple e la 1 ^ k *
        evalLinearTriple e la 2 ^ l * evalLinearTriple e la 0 ^ (n - k - l)) := by
    intro l hl k hk
    rw [Finset.mem_range] at hl hk
    have hm := monomial_triple_has_bounded_expansion (X := X) (J := J) (e := e) (la := la) hG hc hn (show k + l ≤ n by omega)
    have hcf : (scaledHeightSize X.F J).size ((q.coeff l).coeff k) ≤ G^[i + 3] b :=
      hG.up ((scaledHeightSize X.F J).size_coeff_le_iterate hG ((scaledHeightSize X.F J).doubleCoverPoly.size_coeff_le_iterate hG hq l) k) (by omega)
    have h := (hm.smul hcf).mono (hG.val_add_le (i := i + 3) le_rfl le_rfl)
    convert h using 1
    rw [Algebra.smul_def]
    ring
  have hinner : ∀ l ∈ Finset.range (n + 1), HasBoundedHomogeneousExpansion X.F J e n (G^[i + 6] b)
      (∑ k ∈ Finset.range (n + 1 - l), algebraMap X.F X.K ((q.coeff l).coeff k) * evalLinearTriple e la 1 ^ k *
        evalLinearTriple e la 2 ^ l * evalLinearTriple e la 0 ^ (n - k - l)) := by
    intro l hl
    refine (HasBoundedHomogeneousExpansion.sum2 (hRangeBound l hl)).mono ?_
    rw [Finset.card_range]
    exact hG.val_prod_le_add (hG.up ((Nat.sub_le _ _).trans (hG.add_one_le_iterate_succ hn)) (by omega)) (hG.add_one_le_iterate_succ le_rfl)
  refine (HasBoundedHomogeneousExpansion.sum2 hinner).mono (hG.up ?_ (show i + 8 ≤ i + 10 by omega))
  rw [Finset.card_range]
  exact hG.val_prod_le_add (hG.up (hG.add_one_le_iterate_succ hn) (by omega)) (hG.add_one_le_iterate_succ le_rfl)

variable (hG : Good G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.IsHeightBoundedBasis J e)
  (hE : X.IsFourCanonicalChart e la E)
include hG hg hgb hd hc he hE

theorem IsFourCanonicalChart.size_le_of_bounded_expansion {q : X.F[X][Y]} (hq : q.degree < (8 * g - 8 : ℕ))
    (hHomog28 : TotalDegreeLE (8 * g - 8) q)
    (h : HasBoundedHomogeneousExpansion X.F J e (8 * g - 8) (G^[i] b)
      (homogeneousEval4 (8 * g - 8) q (evalLinearTriple e la 0) (evalLinearTriple e la 1) (evalLinearTriple e la 2))) :
    (scaledHeightSize X.F J).bivariatePolySize.size q ≤ G^[i + 20] b := by
  classical
  have hs0 : evalLinearTriple e la 0 ≠ 0 := hE.ne_zero_of_ne_zero.1
  have hnl : 8 * g - 8 ≤ G^[i + 3] b :=
    hG.scheme_sub_le_sum_pair (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (by norm_num)) (hG.up hgb (by omega)))
  have hCardLeIterate : Nat.card (Fin (gridDimension g d)) ≤ G^[i + 6] b :=
    hG.natCard_fin_le_iterate (hG.up (hG.val_prod_le_add (hG.up (hG.add_one_le_iterate_succ hd) (show i + 1 ≤ i + 3 by omega))
      (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (by norm_num)) (hG.up (hG.scheme_sub_le_sum_pair hgb) (by omega)))) (by omega))
  have hcard : Nat.card (TriangularIndex (8 * g - 8)) ≤ G^[i + 6] b :=
    hG.natCard_subtype_le_iterate _ (hG.up (hG.card_prod_le_iterate_succ (hG.natCard_fin_le_iterate (hG.add_one_le_iterate_succ hnl))
      (hG.natCard_fin_le_iterate (hG.up hnl (by omega)))) (by omega))
  have hmono : ∀ p : TriangularIndex (8 * g - 8), HasBoundedHomogeneousExpansion X.F J e (8 * g - 8) (G^[i + 6] b)
      (evalLinearTriple e la 1 ^ (p.1.1 : ℕ) * evalLinearTriple e la 2 ^ (p.1.2 : ℕ) *
        evalLinearTriple e la 0 ^ (8 * g - 8 - p.1.1 - p.1.2)) := fun p =>
    (monomial_triple_has_bounded_expansion hG (hG.up hc (show i ≤ i + 3 by omega)) hnl p.2).mono (hG.up le_rfl (by omega))
  have hmem := homogeneous_eval_mem_monomial_span q (coeff_eq_zero_of_degree_lt hq) (evalLinearTriple e la)
  obtain ⟨cf, hcf, hsum⟩ := HasBoundedProductCoordinates.exists_bounded_span_coeffs hG he.sizeBound7 hCardLeIterate (hG.up hnl (by omega)) hcard hmono
    (h.mono (hG.up le_rfl (by omega))) hmem
  have hTripleSpec := scaled_aeval_lower_terms cf (evalLinearTriple e la) hs0
  have hq' := hHomog28.homogeneous_eval_eq_pow_mul_aeval_aeval hs0 (evalLinearTriple e la 1) (evalLinearTriple e la 2)
  have heq : q = lowerTerms cf := by
    rw [← sub_eq_zero]
    refine hE.plane_model.eq_zero_of_degree_lt_of_eval_zero ?_ ?_
    · rw [hE.natDegree_eq3 hg]
      exact (degree_sub_le _ _).trans_lt (max_lt hq (lower_terms_degree_lt cf))
    · rw [map_sub, sub_eq_zero]
      refine mul_left_cancel₀ (pow_ne_zero (8 * g - 8) hs0) ?_
      simp only [chartX, chartY] at hTripleSpec ⊢
      rw [hTripleSpec, ← hsum, hq']
  have hCoeffSizeBound : ∀ k l, (scaledHeightSize X.F J).size ((q.coeff l).coeff k) ≤ G^[i + 17] b := by
    intro k l
    rw [heq, lowerTerms, finsetSum_coeff, finsetSum_coeff]
    refine (scaledHeightSize X.F J).val_sum_le_log_card hG (hG.card_univ_le_iterate (hG.up hcard (by omega))) fun p _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs
    · rw [coeff_C_mul_X_pow]
      split_ifs
      · exact hG.up (hcf p) (by omega)
      · exact (scaledHeightSize X.F J).size_zero_le_iterate hG
    · rw [coeff_zero]
      exact (scaledHeightSize X.F J).size_zero_le_iterate hG
  exact hG.up ((scaledHeightSize X.F J).bivariate_size_le_of_total_degree hG hHomog28 (hG.up hnl (by omega)) hCoeffSizeBound) (by omega)

end Datum3

end ArithmeticCore.FrobeniusProjectiveFiltration
