/- Reading edition
Bounds the scaled height size of a four-canonical chart equation by the result of
iterating the growth function i + 30 times.
-/

module
public import P.Arithmetic.H.HomogeneousExpansionSizeBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta NumberField Polynomial coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace Datum3

variable {g d c : ℕ} {X : Datum3 g d} {J : ℝ} {e : Fin (gridDimension g d) → X.K}
  {la : Fin 3 → Fin (gridDimension g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}
variable (hG : Good G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.IsHeightBoundedBasis J e)
  (hE : X.IsFourCanonicalChart e la E)
include hG hg hgb hd hc he hE

theorem IsFourCanonicalChart.lower_bound_projectiveStarNorm_hat_sq : (scaledHeightSize X.F J).bivariatePolySize.size E ≤ G^[i + 30] b := by
  have hP := hE.plane_model
  have hs0 : evalLinearTriple e la 0 ≠ 0 := hE.ne_zero_of_ne_zero.1
  have hDegEq : E.natDegree = 8 * g - 8 := hE.natDegree_eq3 hg
  have hETotalDegree : TotalDegreeLE (8 * g - 8) E := hE.total_degree_le hg
  have hEightGLeIterate : 8 * g ≤ G^[i + 3] b := hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (by norm_num)) (hG.up hgb (by omega))
  have hn : 8 * g - 8 ≤ G^[i + 3] b := hG.up ((Nat.sub_le _ _).trans hEightGLeIterate) le_rfl
  have hSubPowDegreeLt : (E - Y ^ (8 * g - 8)).degree < ((8 * g - 8 : ℕ) : WithBot ℕ) := by
    have hEDegree : E.degree = ((8 * g - 8 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hP.monic.ne_zero, hDegEq]
    rw [← hEDegree]
    refine degree_sub_lt_left (by rw [hEDegree, degree_X_pow]) hP.monic.ne_zero ?_
    rw [hP.monic.leadingCoeff, leadingCoeff_X_pow]
  have hSubPowTotalDegree : TotalDegreeLE (8 * g - 8) (E - Y ^ (8 * g - 8)) := hETotalDegree.sub2 (((total_degree_le_Y (R := X.F)).pow _).mono (by simp))
  have heq : homogeneousEval4 (8 * g - 8) (E - Y ^ (8 * g - 8)) (evalLinearTriple e la 0) (evalLinearTriple e la 1) (evalLinearTriple e la 2) =
      (-1 : X.F) • evalLinearTriple e la 2 ^ (8 * g - 8) := by
    have h0 := hP.aeval_eq_zero
    simp only [chartX, chartY] at h0
    rw [hSubPowTotalDegree.homogeneous_eval_eq_pow_mul_aeval_aeval hs0, map_sub, h0, map_pow, aevalAeval_Y, div_pow, zero_sub, mul_neg,
      mul_div_cancel₀ _ (pow_ne_zero _ hs0), neg_one_smul]
  have hThirdLinearExpansion : HasBoundedHomogeneousExpansion X.F J e 1 (G^[i] b) (evalLinearTriple e la 2) := by
    have := HasBoundedHomogeneousExpansion.sum_nat_cast_mul (F := X.F) (J := J) (e := e) (l := fun a => (la 2 a : ℕ))
      (n := G^[i] b) fun a => (Nat.lt_succ_iff.mp (la 2 a).isLt).trans hc
    simpa only [evalLinearTriple, evalLinearForm] using this
  have hDegreeMulIterateLe : (8 * g - 8) * G^[i] b ≤ G^[i + 4] b := hG.val_prod_le_add hn (hG.up le_rfl (by omega))
  have hNegOneSizeLe : (scaledHeightSize X.F J).size (-1 : X.F) ≤ G^[i + 4] b :=
    (scaledHeightSize X.F J).size_neg_le_iterate hG ((scaledHeightSize X.F J).one_le_bound3 hG)
  have hSubPowExpansion : HasBoundedHomogeneousExpansion X.F J e (8 * g - 8) (G^[i + 5] b)
      (homogeneousEval4 (8 * g - 8) (E - Y ^ (8 * g - 8)) (evalLinearTriple e la 0) (evalLinearTriple e la 1) (evalLinearTriple e la 2)) := by
    rw [heq]
    exact ((hThirdLinearExpansion.pow _).smul hNegOneSizeLe).mono (hG.val_add_le le_rfl hDegreeMulIterateLe)
  have hq : (scaledHeightSize X.F J).bivariatePolySize.size (E - Y ^ (8 * g - 8)) ≤ G^[i + 5 + 20] b :=
    IsFourCanonicalChart.size_le_of_bounded_expansion (i := i + 5) hG hg (hG.up hgb (by omega)) (hG.up hd (by omega))
      (hG.up hc (by omega)) he hE hSubPowDegreeLt hSubPowTotalDegree hSubPowExpansion
  have hY : (scaledHeightSize X.F J).bivariatePolySize.size ((Y : X.F[X][Y]) ^ (8 * g - 8)) ≤ G^[i + 5] b :=
    (scaledHeightSize X.F J).bivariatePolySize.twice_pow_le hG ((scaledHeightSize X.F J).doubleCoverPoly.polySize_X_le_iterate hG (i := i + 3) (b := b))
      (hG.up hn (by omega))
  have hsum := (scaledHeightSize X.F J).bivariatePolySize.val_add_le hG hq (hG.up hY (show i + 5 ≤ i + 5 + 20 by omega))
  rw [sub_add_cancel] at hsum
  exact hG.up hsum (by omega)

end Datum3

end ArithmeticCore.FrobeniusProjectiveFiltration
