/- Reading edition
Controls bivariate polynomial sizes through coefficient and degree bounds, deriving growth
estimates for variable swaps, derivatives, curve operators, monomials and substitutions.
-/

module
public import P.Arithmetic.S.SparsePolynomialSizeFunction
public import P.Arithmetic.B.BivariateOperatorsAndCoefficientIndices
public import P.Arithmetic.P.PlaneChartsAndHomogeneousEvaluation
public import P.Arithmetic.T.TwoChartRelationsForPluricanonicalSpans
public import P.Arithmetic.M.MarkedBranchSetsAndLinePolynomials

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

namespace RingSize2

private theorem coeff_coeff_swap5 {R : Type} [CommRing R] (u : R[X][Y]) (j k : ℕ) :
    ((Bivariate.swap u).coeff j).coeff k = (u.coeff k).coeff j := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

private theorem nat_degree_le_of_coeff_ne_zero {S : Type} [Semiring S] {p : S[X]} {B : ℕ} (h : ∀ k, p.coeff k ≠ 0 → k ≤ B) :
    p.natDegree ≤ B :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
    by_contra h'
    have := h N h'
    omega

variable {R : Type} [CommRing R] (ν : RingSize2 R) {G : ℕ → ℕ} (hG : Good G) {i b n d : ℕ} {u v w q : R[X][Y]}
include hG

private theorem bivariate_size_le_of_coeff_bounds (hB : ∀ k l, (u.coeff l).coeff k ≠ 0 → k ≤ G^[i] b ∧ l ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.bivariatePolySize.size u ≤ G^[i + 2] b := by
  refine ν.bivariateSize_le_of_bounds hG (nat_degree_le_of_coeff_ne_zero fun l hl => ?_) (fun l => nat_degree_le_of_coeff_ne_zero fun k hk => (hB k l hk).1) hc
  by_contra h
  exact hl (Polynomial.ext fun k => by_contra fun hk => h (hB k l hk).2)

private theorem indices_le_of_bivariate_size (hu : ν.bivariatePolySize.size u ≤ G^[i] b) {k l : ℕ} (h : (u.coeff l).coeff k ≠ 0) :
    k ≤ G^[i + 1] b ∧ l ≤ G^[i + 1] b := by
  have hl : u.coeff l ≠ 0 := fun h0 => h (by simp [h0])
  exact ⟨(le_natDegree_of_ne_zero h).trans (ν.natDegree_le2 hG (ν.doubleCoverPoly.size_coeff_le_iterate hG hu l)),
    hG.up ((le_natDegree_of_ne_zero hl).trans (ν.doubleCoverPoly.natDegree_le2 hG hu)) (by omega)⟩

private theorem coeff_coeff_size_le (hu : ν.bivariatePolySize.size u ≤ G^[i] b) (k l : ℕ) : ν.size ((u.coeff l).coeff k) ≤ G^[i + 2] b :=
  ν.size_coeff_le_iterate hG (ν.doubleCoverPoly.size_coeff_le_iterate hG hu l) k

theorem size_swap_le_iterate (hu : ν.bivariatePolySize.size u ≤ G^[i] b) : ν.bivariatePolySize.size (Bivariate.swap u) ≤ G^[i + 6] b := by
  refine hG.up (ν.bivariate_size_le_of_coeff_bounds hG (i := i + 2) (fun k l h => ?_) (fun k l => ?_)) (by omega)
  · rw [coeff_coeff_swap5] at h
    obtain ⟨h1, h2⟩ := ν.indices_le_of_bivariate_size hG hu h
    exact ⟨hG.up h2 (by omega), hG.up h1 (by omega)⟩
  · rw [coeff_coeff_swap5]
    exact ν.coeff_coeff_size_le hG hu l k

theorem partial_x_size_le (hu : ν.bivariatePolySize.size u ≤ G^[i] b) : ν.bivariatePolySize.size (partialX2 u) ≤ G^[i + 16] b := by
  unfold partialX2
  exact hG.up (ν.size_swap_le_iterate hG (ν.doubleCoverPoly.size_derivative_le_iterate hG (ν.size_swap_le_iterate hG hu))) (by omega)

theorem curve_derivation_size_le (hq : ν.bivariatePolySize.size q ≤ G^[i] b) (hu : ν.bivariatePolySize.size u ≤ G^[i] b) :
    ν.bivariatePolySize.size (curveDerivation2 q u) ≤ G^[i + 18] b := by
  unfold curveDerivation2
  exact hG.up (ν.bivariatePolySize.scheme_sub_le_sum_pair hG
    (ν.bivariatePolySize.val_prod_le_add hG (hG.up (ν.doubleCoverPoly.size_derivative_le_iterate hG hq) (by omega)) (ν.partial_x_size_le hG hu))
    (ν.bivariatePolySize.val_prod_le_add hG (ν.partial_x_size_le hG hq) (hG.up (ν.doubleCoverPoly.size_derivative_le_iterate hG hu) (by omega)))) (by omega)

theorem weighted_curve_operator_size_le (hq : ν.bivariatePolySize.size q ≤ G^[i] b) (hu : ν.bivariatePolySize.size u ≤ G^[i] b)
    (hWitness : ν.bivariatePolySize.size v ≤ G^[i] b) : ν.bivariatePolySize.size (weightedCurveOperator q u v) ≤ G^[i + 20] b := by
  unfold weightedCurveOperator
  exact hG.up (ν.bivariatePolySize.scheme_sub_le_sum_pair hG
    (ν.bivariatePolySize.val_prod_le_add hG (hG.up hu (by omega)) (ν.curve_derivation_size_le hG hq hWitness))
    (ν.bivariatePolySize.val_prod_le_add hG (hG.up hWitness (by omega)) (ν.curve_derivation_size_le hG hq hu))) (by omega)

omit ν in
theorem _root_.ArithmeticCore.V.Vojta.Good.card_bivariate_coeff_index_le (hd : d ≤ G^[i] b) : Nat.card (BivariateCoeffIndex d) ≤ G^[i + 2] b := by
  have h1 : Nat.card (BivariateCoeffIndex d) ≤ (d + 1) * (d + 1) :=
    (Finite.card_subtype_le _).trans (by simp)
  have h2 : (d + 1) * (d + 1) ≤ G^[i + 1] b := by
    rw [← sq]
    exact hG.mul_le_next_iterate2 (by omega) (by omega)
  exact hG.up (h1.trans h2) (by omega)

theorem bivariate_of_coeffs_size_le {A : BivariateCoeffIndex d → R} (hd : d ≤ G^[i] b) (hA : ∀ t, ν.size (A t) ≤ G^[i] b) :
    ν.bivariatePolySize.size (bivariateOfCoeffs2 A) ≤ G^[i + 4] b := by
  unfold bivariateOfCoeffs2
  have hc : (Finset.univ : Finset (BivariateCoeffIndex d)).card ≤ G^[i + 2] b := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hG.card_bivariate_coeff_index_le hd
  refine hG.up (ν.bivariatePolySize.val_sum_le_log_card hG hc fun t _ => ?_) (by omega)
  have h1 : t.1.1.val ≤ G^[i] b := (Nat.lt_succ_iff.mp t.1.1.isLt).trans hd
  have h2 : t.1.2.val ≤ G^[i] b := (Nat.lt_succ_iff.mp t.1.2.isLt).trans hd
  exact ν.doubleCoverPoly.size_monomial_le_iterate hG (hG.up h2 (by omega)) (ν.size_monomial_le_iterate hG h1 (hA t))

theorem monic_bivariate_of_coeffs_size_le {A : BivariateCoeffIndex d → R} (hd : d ≤ G^[i] b) (hA : ∀ t, ν.size (A t) ≤ G^[i] b) :
    ν.bivariatePolySize.size (monicBivariateOfCoeffs A) ≤ G^[i + 5] b := by
  unfold monicBivariateOfCoeffs
  have h1 := ν.bivariate_of_coeffs_size_le hG (A := fun t => if t.1.2.val < d then A t else 0) hd
    (fun t => ν.size_ite_le hG (hA t) (ν.size_zero_le_iterate hG))
  have h2 := ν.bivariatePolySize.twice_pow_le hG (ν.doubleCoverPoly.polySize_X_le_iterate hG (i := i + 2) (b := b)) (hG.up hd (show i ≤ i + 3 by omega))
  exact ν.bivariatePolySize.val_add_le hG h2 h1

theorem bivariate_coeff_size_le (hu : ν.bivariatePolySize.size u ≤ G^[i] b) (t : BivariateCoeffIndex d) :
    ν.size (bivariateCoeff3 d u t) ≤ G^[i + 2] b := by
  unfold bivariateCoeff3
  exact ν.coeff_coeff_size_le hG hu _ _

theorem nested_monomial_one_size_le {k l : ℕ} (hk : k ≤ G^[i] b) (hl : l ≤ G^[i] b) :
    ν.bivariatePolySize.size (monomial l (monomial k (1 : R))) ≤ G^[i + 2] b :=
  ν.doubleCoverPoly.size_monomial_le_iterate hG (hG.up hl (by omega)) (ν.size_monomial_le_iterate hG hk (ν.one_le_bound3 hG))

theorem bivariate_monomial_size_le (hn : n ≤ G^[i] b) (a : Fin (n + 1) × Fin (n - 1)) :
    ν.bivariatePolySize.size (bivariateMonomial R n a) ≤ G^[i + 2] b := by
  unfold bivariateMonomial
  exact ν.nested_monomial_one_size_le hG ((Nat.lt_succ_iff.mp a.1.isLt).trans hn)
    ((a.2.isLt.le.trans (Nat.sub_le n 1)).trans hn)

theorem homogeneous_eval_size_le {S : Type} [CommRing S] [Algebra R S] (μ : RingSize2 S)
    (hμ : ∀ r, μ.size (algebraMap R S r) ≤ ν.size r) {x y z : S} (hd : d ≤ G^[i] b)
    (hq : ν.bivariatePolySize.size q ≤ G^[i] b) (hx : μ.size x ≤ G^[i] b) (hy : μ.size y ≤ G^[i] b) (hz : μ.size z ≤ G^[i] b) :
    μ.size (homogeneousEval4 d q x y z) ≤ G^[i + 8] b := by
  unfold homogeneousEval4
  have hSuccLe : d + 1 ≤ G^[i + 1] b :=
    le_trans (by simp) (hG.mul_le_next_iterate2 (i := i) (b := b) (x := d + 1) (y := 1) (by omega) (by omega))
  refine hG.up (μ.val_sum_le_log_card hG (i := i + 7) ?_ fun j hj => μ.val_sum_le_log_card hG (i := i + 6) ?_ fun k hk => ?_) (by omega)
  · rw [Finset.card_range]
    exact hG.up hSuccLe (by omega)
  · rw [Finset.card_range]
    exact hG.up ((Nat.sub_le _ _).trans hSuccLe) (by omega)
  · have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    have hjLe : j ≤ G^[i + 2] b := hG.up ((show j ≤ d by omega).trans hd) (by omega)
    have hkLe : k ≤ G^[i + 2] b := hG.up ((show k ≤ d by omega).trans hd) (by omega)
    have hDiffLe : d - k - j ≤ G^[i + 2] b := hG.up ((show d - k - j ≤ d by omega).trans hd) (by omega)
    have ha : μ.size (algebraMap R S ((q.coeff j).coeff k)) ≤ G^[i + 2] b := (hμ _).trans (ν.coeff_coeff_size_le hG hq k j)
    have hy' := μ.twice_pow_le hG (hG.up hy (show i ≤ i + 2 by omega)) hkLe
    have hz' := μ.twice_pow_le hG (hG.up hz (show i ≤ i + 2 by omega)) hjLe
    have hx' := μ.twice_pow_le hG (hG.up hx (show i ≤ i + 2 by omega)) hDiffLe
    have h1 := μ.val_prod_le_add hG (hG.up ha (show i + 2 ≤ i + 3 by omega)) hy'
    have h2 := μ.val_prod_le_add hG h1 (hG.up hz' (by omega))
    exact μ.val_prod_le_add hG h2 (hG.up hx' (by omega))

theorem homogeneous_substitution_size_le (hd : d ≤ G^[i] b) (hq : ν.bivariatePolySize.size q ≤ G^[i] b) (hw : ν.bivariatePolySize.size w ≤ G^[i] b)
    (hu : ν.bivariatePolySize.size u ≤ G^[i] b) (hWitness : ν.bivariatePolySize.size v ≤ G^[i] b) :
    ν.bivariatePolySize.size (homogeneousEval4 d q w u v) ≤ G^[i + 8] b := by
  have hμ : ∀ r, ν.bivariatePolySize.size (algebraMap R R[X][Y] r) ≤ ν.size r := fun r => by
    rw [show algebraMap R R[X][Y] r = C (C r) by simp [Polynomial.algebraMap_apply]]
    exact (ν.doubleCoverPoly.polySize_C_le _).trans (ν.polySize_C_le r)
  exact ν.homogeneous_eval_size_le hG ν.bivariatePolySize hμ hd hq hw hu hWitness

theorem indexed_polynomial_size_le {ι : Type} [Fintype ι] [DecidableEq ι] {r : IndexQuadruple ι → R} (hι : Nat.card ι ≤ G^[i] b)
    (hr : ∀ t, ν.size (r t) ≤ G^[i] b) (a : MarkedBranchSet ι) : ν.doubleCoverPoly.size (markedSetPolynomial r a) ≤ G^[i + 5] b := by
  simp only [markedSetPolynomial, Difference.factorProduct2]
  have hc : (Finset.univ : Finset ι).card ≤ G^[i + 3] b := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hG.up hι (by omega)
  refine hG.up (ν.doubleCoverPoly.size_prod_le_iterate hG hc fun l _ => ?_) (by omega)
  unfold Difference.chartFactor
  refine ν.doubleCoverPoly.size_ite_le hG ?_ ?_
  · exact hG.up (ν.doubleCoverPoly.scheme_sub_le_sum_pair hG (ν.polySize_X_le_iterate hG (i := i)) (hG.up (ν.polySize_C_le_iterate hG (hr _)) (by omega))) (by omega)
  · exact ν.doubleCoverPoly.scheme_sub_le_sum_pair hG (ν.doubleCoverPoly.one_le_bound3 hG)
      (ν.doubleCoverPoly.val_prod_le_add hG (hG.up (ν.polySize_C_le_iterate hG (hr _)) (show i ≤ i + 1 by omega)) (ν.polySize_X_le_iterate hG (i := i)))

theorem bivariate_size_le_of_total_degree (hu : TotalDegreeLE d u) (hd : d ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.bivariatePolySize.size u ≤ G^[i + 2] b := by
  refine ν.bivariate_size_le_of_coeff_bounds hG (fun k l h => ?_) hc
  have := hu k l h
  exact ⟨(show k ≤ d by omega).trans hd, (show l ≤ d by omega).trans hd⟩

end RingSize2

end ArithmeticCore.FrobeniusProjectiveFiltration
