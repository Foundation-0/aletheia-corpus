/- Reading edition
Derives explicit growth iterate bounds for chart equations, coordinate numerators, unit
and cover witnesses, homogenized derivatives, transition operators and branch polynomials.
-/

module
public import P.Arithmetic.W.WeightedBasisCombinatorialBounds
public import P.Arithmetic.P.PolynomialDivisionSizeBounds

@[expose] public section

noncomputable section

open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {R : Type} [CommRing R] {ν : RingSize2 R} {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {σ : RectangleRepresentation}
include hG

namespace RectangleRepresentation.PolynomialSizeBound

section Point
variable (h : σ.PolynomialSizeBound (G^[i] b)) {x : σ.ChartParameterIndex → R} (hx : ∀ l, ν.size (x l) ≤ G^[i] b)
include h hx

theorem size_equation_le (c : σ.Γ) : ν.bivariatePolySize.size (RectangleRepresentation.equation2 x c) ≤ G^[i + 10] b :=
  hG.up (ν.monic_bivariate_of_coeffs_size_le hG (h.plane_degree_le_iterate hG) fun _ => hG.up (hx _) (by omega)) (by omega)

theorem size_coordinateNumerator_le (c : σ.Γ) (t : σ.coefficientSpace) : ν.bivariatePolySize.size
    (RectangleRepresentation.chartNumerator x c t) ≤ G^[i + 10] b :=
  hG.up (ν.bivariate_of_coeffs_size_le hG (h.weight_mul_degree_sq_le_iterate hG t) fun _ => hG.up (hx _) (by omega)) (by omega)

theorem size_unitWitness_le (c : σ.Γ) : ν.bivariatePolySize.size (RectangleRepresentation.unitWitness x c) ≤ G^[i + 10] b :=
  hG.up (ν.bivariate_of_coeffs_size_le hG (hG.val_add_le (h.plane_degree_le_iterate hG)
      (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num)))
    fun _ => hG.up (hx _) (by omega)) (by omega)

theorem size_coverWitness_le (k : Fin 2) (j : Fin 3) (k' : Fin 2) :
    ν.bivariatePolySize.size (RectangleRepresentation.coverWitness x k j k') ≤ G^[i + 10] b :=
  hG.up (ν.bivariate_of_coeffs_size_le hG (hG.add_one_le_iterate_succ (hG.val_prod_le_add
      (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num)) (h.plane_degree_le_iterate hG)))
    fun _ => hG.up (hx _) (by omega)) (by omega)

end Point

end RectangleRepresentation.PolynomialSizeBound

theorem RectangleRepresentation.size_chartHomogenization_le {N : σ.coefficientSpace → R[X][Y]} (hN : ∀ t,
    ν.bivariatePolySize.size (N t) ≤ G^[i] b) (c : σ.Γ) {d : ℕ}
    (hd : d ≤ G^[i] b) {q : R[X][Y]} (hq : ν.bivariatePolySize.size q ≤ G^[i] b) :
    ν.bivariatePolySize.size (σ.evalHomogenizedNumerator N c d q) ≤ G^[i + 8] b :=
  ν.homogeneous_substitution_size_le hG hd hq (hN _) (hN _) (hN _)

theorem RectangleRepresentation.PolynomialSizeBound.size_homogenizedDerivative_le (h : σ.PolynomialSizeBound
    (G^[i] b)) {E : σ.Γ → R[X][Y]} {N : σ.coefficientSpace → R[X][Y]}
    (hE : ∀ c, ν.bivariatePolySize.size (E c) ≤ G^[i] b) (hN : ∀ t, ν.bivariatePolySize.size (N t) ≤
        G^[i] b) (c : σ.Γ) :
    ν.bivariatePolySize.size (σ.homogenizedDerivative E N c) ≤ G^[i + 14] b :=
  hG.up (RectangleRepresentation.size_chartHomogenization_le (i := i + 4) hG (fun t => hG.up (hN t) (by omega)) c
    (hG.scheme_sub_le_sum_pair (hG.up (h.plane_degree_le_iterate hG) (by omega)))
        (ν.doubleCoverPoly.size_derivative_le_iterate hG (hE c))) (by omega)

theorem RectangleRepresentation.size_chartTransitionOperator_le {E : σ.Γ → R[X][Y]} {N : σ.coefficientSpace → R[X][Y]}
    (hE : ∀ c, ν.bivariatePolySize.size (E c) ≤ G^[i] b) (hN : ∀ t, ν.bivariatePolySize.size (N t) ≤
        G^[i] b) (c : σ.Γ) :
    ν.bivariatePolySize.size (σ.chartTransitionOperator E N c) ≤ G^[i + 20] b :=
  ν.weighted_curve_operator_size_le hG (hE _) (hN _) (hN _)

theorem BranchSetup.PolynomialSizeBound.size_branchPolynomial_le {β : BranchSetup σ} (h : β.PolynomialSizeBound
    (G^[i] b)) {y : β.BranchParameterIndex → R}
    (hy : ∀ l, ν.size (y l) ≤ G^[i] b) : ν.doubleCoverPoly.size (BranchSetup.branchPolynomial y) ≤ G^[i + 5] b := by
  unfold BranchSetup.branchPolynomial
  have hd : (Finset.univ : Finset (Fin β.d)).card ≤ G^[i + 1] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up h.degree (by omega)
  have hs := ν.doubleCoverPoly.val_sum_le_log_card hG hd fun j _ =>
    ν.size_monomial_le_iterate hG (hG.up (i := i) (j.isLt.le.trans h.degree) le_rfl) (hy (.coeff j))
  have hp := ν.doubleCoverPoly.twice_pow_le hG (ν.polySize_X_le_iterate hG (i := i)) (hG.up h.degree (by omega))
  exact hG.up (ν.doubleCoverPoly.val_add_le hG hp (hG.up hs (by omega))) (by omega)

end ArithmeticCore.FrobeniusProjectiveFiltration
