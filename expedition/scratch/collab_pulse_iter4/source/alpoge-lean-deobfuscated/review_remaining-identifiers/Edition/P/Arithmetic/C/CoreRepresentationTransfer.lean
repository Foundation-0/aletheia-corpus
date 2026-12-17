/- Reading edition
Combines naturality of representation polynomials with stage-index transfer of
divisibilities and dual pairings to show the core representation conditions pass from one
specialization to another.
-/

module
public import P.Arithmetic.I.IteratedSizeBoundsForChartOperations
public import P.Arithmetic.S.StageIndexTransfersPolynomialFacts
public import P.Arithmetic.C.ChartAndBranchPolynomialNaturality

@[expose] public section

noncomputable section

open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : RingSize2 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} {i b : ℕ} {σ : RectangleRepresentation}

private theorem equation_natural (c : σ.Γ) : IsNaturalBivariatePolynomial (ι := σ.ChartParameterIndex) fun _ _ x => RectangleRepresentation.equation2 x c :=
  fun _ _ _ _ f x => RectangleRepresentation.equation_map2 f x c

private theorem coordinateNumerator_natural (c : σ.Γ) (t : σ.coefficientSpace) : IsNaturalBivariatePolynomial (ι := σ.ChartParameterIndex) fun _ _ x => RectangleRepresentation.chartNumerator x c t :=
  fun _ _ _ _ f x => RectangleRepresentation.coordinateNumerator_map f x c t

private theorem polarTerm_natural (c : σ.Γ) :
    IsNaturalBivariatePolynomial (ι := σ.ChartParameterIndex) fun _ _ x => σ.homogenizedDerivative (RectangleRepresentation.equation2 x) (RectangleRepresentation.baseNumerator x) c :=
  RectangleRepresentation.homogenizedDerivative_natural equation_natural (fun t => coordinateNumerator_natural σ.baseChart t) c

private theorem congruenceCondition_map_iff {S : Type} [CommRing S] (f : R →+* S) (E : σ.Γ → R[X][Y]) (N : σ.coefficientSpace → R[X][Y])
    (c : σ.Γ) (k : ℕ) (u u' : R[X][Y]) :
    σ.IsChartTransition (fun c => (E c).map (mapRingHom f)) (fun t => (N t).map (mapRingHom f)) c k
        (u.map (mapRingHom f)) (u'.map (mapRingHom f)) ↔
      (E σ.baseChart).map (mapRingHom f) ∣ (u * (N (σ.s c 0) ^ (σ.chartDegree2 + 2) * σ.homogenizedDerivative E N c ^ σ.chartDegree2) ^ k -
        σ.evalHomogenizedNumerator N c (k * σ.chartDegree2 ^ 2) u' *
          (σ.chartTransitionOperator E N c * derivative (E σ.baseChart) ^ (σ.chartDegree2 - 1)) ^ k).map (mapRingHom f) := by
  simp only [RectangleRepresentation.IsChartTransition]
  rw [RectangleRepresentation.homogenizedDerivative_map, RectangleRepresentation.chartTransitionOperator_map, RectangleRepresentation.chartHomogenization_map, derivative_map]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]

variable (hG : Good G)
include hG

private theorem dvd_transfer_of_natural (h : BoundedKernelInclusion ν (G^[i + 10] b) π ρ) {x : σ.ChartParameterIndex → R} {P E : BivariateExpression σ.ChartParameterIndex}
    (hP : IsNaturalBivariatePolynomial P) (hE : IsNaturalBivariatePolynomial E) (hm : (P R x).Monic) (hPs : ν.bivariatePolySize.size (P R x) ≤ G^[i] b)
    (hSizeLe30 : ν.bivariatePolySize.size (E R x) ≤ G^[i] b) (hd : P B (fun l => ρ (x l)) ∣ E B fun l => ρ (x l)) :
    P A (fun l => π (x l)) ∣ E A fun l => π (x l) := by
  rw [hP R B ρ x, hE R B ρ x] at hd
  rw [hP R A π x, hE R A π x]
  exact h.bivariate_dvd_map_of_monic hG hm hPs hSizeLe30 hd

private theorem dualPairing_transfer_of_natural (h : BoundedKernelInclusion ν (G^[i + 6] b) π ρ) {x : σ.ChartParameterIndex → R} {α : Type} [DecidableEq α]
    {d : ℕ} {l : α → BivariateCoeffIndex d → σ.ChartParameterIndex} {v : α → BivariateExpression σ.ChartParameterIndex} (hWitness : ∀ a, IsNaturalBivariatePolynomial (v a))
    (hd : d ≤ G^[i] b) (hx : ∀ w, ν.size (x w) ≤ G^[i] b) (hvs : ∀ a, ν.bivariatePolySize.size (v a R x) ≤ G^[i] b)
    (H : IsCoefficientDual (fun a q => ρ (x (l a q))) fun a => v a B fun w => ρ (x w)) :
    IsCoefficientDual (fun a q => π (x (l a q))) fun a => v a A fun w => π (x w) := by
  have hMapRho : (fun a => v a B fun w => ρ (x w)) = fun a => (v a R x).map (mapRingHom ρ) :=
    funext fun a => hWitness a R B ρ x
  have hMapPi : (fun a => v a A fun w => π (x w)) = fun a => (v a R x).map (mapRingHom π) :=
    funext fun a => hWitness a R A π x
  rw [hMapRho] at H
  rw [hMapPi]
  exact h.coefficient_pairing hG hd (fun a q => hx (l a q)) hvs H

theorem BoundedKernelInclusion.transfer_polynomial_pair_relation (h : BoundedKernelInclusion ν (G^[i + 40] b) π ρ) (hσ : σ.PolynomialSizeBound (G^[i] b)) {E : σ.Γ → R[X][Y]}
    {N : σ.coefficientSpace → R[X][Y]} (hm : (E σ.baseChart).Monic) (hE : ∀ c, ν.bivariatePolySize.size (E c) ≤ G^[i] b)
    (hN : ∀ t, ν.bivariatePolySize.size (N t) ≤ G^[i] b) {c : σ.Γ} {k : ℕ} (hk : k ≤ G^[i] b) {u u' : R[X][Y]}
    (hu : ν.bivariatePolySize.size u ≤ G^[i] b) (hu' : ν.bivariatePolySize.size u' ≤ G^[i] b)
    (H : σ.IsChartTransition (fun c => (E c).map (mapRingHom ρ)) (fun t => (N t).map (mapRingHom ρ)) c k
      (u.map (mapRingHom ρ)) (u'.map (mapRingHom ρ))) :
    σ.IsChartTransition (fun c => (E c).map (mapRingHom π)) (fun t => (N t).map (mapRingHom π)) c k
      (u.map (mapRingHom π)) (u'.map (mapRingHom π)) := by
  have hp : σ.chartDegree2 ≤ G^[i + 3] b := hσ.plane_degree_le_iterate hG
  have hSizeHom : ν.bivariatePolySize.size (σ.homogenizedDerivative E N c) ≤ G^[i + 14] b := hσ.size_homogenizedDerivative_le hG hE hN c
  have hwr : ν.bivariatePolySize.size (σ.chartTransitionOperator E N c) ≤ G^[i + 20] b := RectangleRepresentation.size_chartTransitionOperator_le hG hE hN c
  have hA : ν.bivariatePolySize.size (N (σ.s c 0) ^ (σ.chartDegree2 + 2) * σ.homogenizedDerivative E N c ^ σ.chartDegree2) ≤ G^[i + 16] b :=
    ν.bivariatePolySize.val_prod_le_add hG
      (hG.up (ν.bivariatePolySize.twice_pow_le hG (hG.up (hN _) (by omega)) (hG.add_one_le_iterate_succ (hG.add_one_le_iterate_succ hp))) (by omega))
      (ν.bivariatePolySize.twice_pow_le hG hSizeHom (hG.up hp (by omega)))
  have hB : ν.bivariatePolySize.size (u * (N (σ.s c 0) ^ (σ.chartDegree2 + 2) * σ.homogenizedDerivative E N c ^ σ.chartDegree2) ^ k) ≤
      G^[i + 18] b :=
    ν.bivariatePolySize.val_prod_le_add hG (hG.up hu (by omega)) (ν.bivariatePolySize.twice_pow_le hG hA (hG.up hk (by omega)))
  have hd : k * σ.chartDegree2 ^ 2 ≤ G^[i + 5] b :=
    hG.val_prod_le_add (hG.up hk (by omega)) (hG.twice_pow_le hp (hG.le_iterate_add_two_of_le_thousand2 (by norm_num)))
  have hC : ν.bivariatePolySize.size (σ.evalHomogenizedNumerator N c (k * σ.chartDegree2 ^ 2) u') ≤ G^[i + 13] b :=
    RectangleRepresentation.size_chartHomogenization_le hG (i := i + 5) (fun t => hG.up (hN t) (by omega)) c hd (hG.up hu' (by omega))
  have hD : ν.bivariatePolySize.size (σ.chartTransitionOperator E N c * derivative (E σ.baseChart) ^ (σ.chartDegree2 - 1)) ≤ G^[i + 21] b :=
    ν.bivariatePolySize.val_prod_le_add hG hwr (hG.up (ν.bivariatePolySize.twice_pow_le hG (ν.doubleCoverPoly.size_derivative_le_iterate hG (hE _))
      (hG.up (hG.scheme_sub_le_sum_pair hp) (by omega))) (by omega))
  have hF : ν.bivariatePolySize.size (u * (N (σ.s c 0) ^ (σ.chartDegree2 + 2) * σ.homogenizedDerivative E N c ^ σ.chartDegree2) ^ k -
      σ.evalHomogenizedNumerator N c (k * σ.chartDegree2 ^ 2) u' *
        (σ.chartTransitionOperator E N c * derivative (E σ.baseChart) ^ (σ.chartDegree2 - 1)) ^ k) ≤ G^[i + 30] b :=
    hG.up (ν.bivariatePolySize.scheme_sub_le_sum_pair hG (hG.up hB (by omega))
      (ν.bivariatePolySize.val_prod_le_add hG (hG.up hC (by omega)) (ν.bivariatePolySize.twice_pow_le hG hD (hG.up hk (by omega))))) (by omega)
  exact (congruenceCondition_map_iff π E N c k u u').2
    (h.bivariate_dvd_map_of_monic hG (i := i + 30) hm (hG.up (hE _) (by omega)) hF ((congruenceCondition_map_iff ρ E N c k u u').1 H))

section Core

variable (h : BoundedKernelInclusion ν (G^[i + 60] b) π ρ) (hσ : σ.PolynomialSizeBound (G^[i] b)) {x : σ.ChartParameterIndex → R}
  (hx : ∀ l, ν.size (x l) ≤ G^[i] b) (H : RectangleRepresentation.Core fun l => ρ (x l))
include h hσ hx H

private theorem irred_dualPairing (c : σ.Γ) :
    IsCoefficientDual (fun a q => π (x (.irred c a q))) fun a => weightedCurveOperator (RectangleRepresentation.equation2 (fun l => π (x l)) c)
      (derivative (RectangleRepresentation.equation2 (fun l => π (x l)) c)) (bivariateMonomial A σ.chartDegree2 a) %ₘ
        RectangleRepresentation.equation2 (fun l => π (x l)) c := by
  have hE : ν.bivariatePolySize.size (RectangleRepresentation.equation2 x c) ≤ G^[i + 10] b := hσ.size_equation_le hG hx c
  have hp : σ.chartDegree2 ≤ G^[i + 3] b := hσ.plane_degree_le_iterate hG
  refine dualPairing_transfer_of_natural hG (i := i + 42) (h.dropUnit hG (by omega)) (l := fun a q => .irred c a q)
    (fun a => ((equation_natural c).weightedCurveOperator (equation_natural c).derivative2 (IsNaturalBivariatePolynomial.bivariateMonomial _ a)).modByMonic2
      (equation_natural c) fun _ _ y => RectangleRepresentation.equation_monic y c)
    (hG.up (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num)) hp) (by omega)) (fun w => hG.up (hx w) (by omega))
    (fun a => ?_) (H.irred c)
  exact ν.doubleCoverPoly.mod_by_monic_size_le hG (i := i + 34)
    (ν.weighted_curve_operator_size_le hG (hG.up hE (by omega)) (ν.doubleCoverPoly.size_derivative_le_iterate hG hE)
      (ν.bivariate_monomial_size_le hG (hG.up hp (by omega)) a))
    (hG.up hE (by omega))

private theorem equation_dvd_wronskian (c : σ.Γ) :
    RectangleRepresentation.equation2 (fun l => π (x l)) c ∣
      RectangleRepresentation.chartNumerator (fun l => π (x l)) c (σ.s c 0) * RectangleRepresentation.unitWitness (fun l => π (x l)) c -
      derivative (RectangleRepresentation.equation2 (fun l => π (x l)) c) ^ (4 * σ.chartDegree2 + 1) := by
  have hE : ν.bivariatePolySize.size (RectangleRepresentation.equation2 x c) ≤ G^[i + 10] b := hσ.size_equation_le hG hx c
  have hp : σ.chartDegree2 ≤ G^[i + 3] b := hσ.plane_degree_le_iterate hG
  refine dvd_transfer_of_natural hG (i := i + 16) (h.dropUnit hG (by omega)) (equation_natural c)
    (((coordinateNumerator_natural c (σ.s c 0)).mul (IsNaturalBivariatePolynomial.bivariateOfCoeffs2 fun q => .unit c q)).sub2
      ((equation_natural c).derivative2.pow (4 * σ.chartDegree2 + 1))) (RectangleRepresentation.equation_monic x c) (hG.up hE (by omega)) ?_
    (H.unit c)
  exact ν.bivariatePolySize.scheme_sub_le_sum_pair hG
    (hG.up (ν.bivariatePolySize.val_prod_le_add hG (hσ.size_coordinateNumerator_le hG hx c _) (hσ.size_unitWitness_le hG hx c)) (by omega))
    (ν.bivariatePolySize.twice_pow_le hG (hG.up (ν.doubleCoverPoly.size_derivative_le_iterate hG hE) (by omega))
      (hG.up (hG.add_one_le_iterate_succ (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num)) hp)) (by omega)))

private theorem nonzero_dualPairing (c : σ.Γ) :
    IsCoefficientDual (fun (_ : Unit) q => π (x (.nonzero c q))) fun _ =>
      (RectangleRepresentation.baseNumerator (fun l => π (x l)) (σ.s c 0) *
          σ.homogenizedDerivative (RectangleRepresentation.equation2 (fun l => π (x l))) (RectangleRepresentation.baseNumerator (fun l => π (x l))) c) %ₘ
        RectangleRepresentation.baseEquation (fun l => π (x l)) := by
  have hE : ∀ c, ν.bivariatePolySize.size (RectangleRepresentation.equation2 x c) ≤ G^[i + 10] b := hσ.size_equation_le hG hx
  have hN : ∀ t, ν.bivariatePolySize.size (RectangleRepresentation.baseNumerator x t) ≤ G^[i + 10] b := hσ.size_coordinateNumerator_le hG hx σ.baseChart
  have hp : σ.chartDegree2 ≤ G^[i + 3] b := hσ.plane_degree_le_iterate hG
  have hSizeHom : ν.bivariatePolySize.size (σ.homogenizedDerivative (RectangleRepresentation.equation2 x) (RectangleRepresentation.baseNumerator x) c) ≤ G^[i + 24] b :=
    (hσ.mono (hG.iterate_growth_le_tower (by omega) le_rfl)).size_homogenizedDerivative_le hG hE hN c
  refine dualPairing_transfer_of_natural hG (i := i + 33) (h.dropUnit hG (by omega)) (α := Unit) (l := fun _ q => .nonzero c q)
    (fun _ => ((coordinateNumerator_natural σ.baseChart (σ.s c 0)).mul (polarTerm_natural c)).modByMonic2
      (equation_natural σ.baseChart) fun _ _ y => RectangleRepresentation.equation_monic y σ.baseChart)
    (hG.up (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 2) (by norm_num)) (hG.twice_pow_le hp (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num))))
      (by omega))
    (fun w => hG.up (hx w) (by omega)) (fun _ => ?_) (H.nonzero c)
  exact ν.doubleCoverPoly.mod_by_monic_size_le hG (i := i + 25)
    (ν.bivariatePolySize.val_prod_le_add hG (hG.up (hN _) (by omega)) hSizeHom) (hG.up (hE _) (by omega))

private theorem specialized_dvd_coordinate_relations :
    RectangleRepresentation.baseEquation (fun l => π (x l)) ∣
        RectangleRepresentation.baseNumerator (fun l => π (x l)) (σ.s σ.baseChart 1) -
          C X * RectangleRepresentation.baseNumerator (fun l => π (x l)) (σ.s σ.baseChart 0) ∧
      RectangleRepresentation.baseEquation (fun l => π (x l)) ∣
        RectangleRepresentation.baseNumerator (fun l => π (x l)) (σ.s σ.baseChart 2) -
          Y * RectangleRepresentation.baseNumerator (fun l => π (x l)) (σ.s σ.baseChart 0) := by
  have hE : ν.bivariatePolySize.size (RectangleRepresentation.baseEquation x) ≤ G^[i + 10] b := hσ.size_equation_le hG hx _
  have hN : ∀ t, ν.bivariatePolySize.size (RectangleRepresentation.baseNumerator x t) ≤ G^[i + 10] b := hσ.size_coordinateNumerator_le hG hx σ.baseChart
  constructor
  · refine dvd_transfer_of_natural hG (i := i + 12) (h.dropUnit hG (by omega)) (equation_natural σ.baseChart)
      ((coordinateNumerator_natural _ (σ.s σ.baseChart 1)).sub2 (IsNaturalBivariatePolynomial.inner_variable.mul (coordinateNumerator_natural _ (σ.s σ.baseChart 0))))
      (RectangleRepresentation.equation_monic x _) (hG.up hE (by omega)) ?_ H.hDividesDiff
    exact ν.bivariatePolySize.scheme_sub_le_sum_pair hG (hG.up (hN _) (by omega))
      (ν.bivariatePolySize.val_prod_le_add hG (ν.doubleCoverPoly.polySize_C_le_iterate hG (ν.polySize_X_le_iterate hG (i := i + 9))) (hN _))
  · refine dvd_transfer_of_natural hG (i := i + 12) (h.dropUnit hG (by omega)) (equation_natural σ.baseChart)
      ((coordinateNumerator_natural _ (σ.s σ.baseChart 2)).sub2 (IsNaturalBivariatePolynomial.outer_variable.mul (coordinateNumerator_natural _ (σ.s σ.baseChart 0))))
      (RectangleRepresentation.equation_monic x _) (hG.up hE (by omega)) ?_ H.hDivides6
    exact ν.bivariatePolySize.scheme_sub_le_sum_pair hG (hG.up (hN _) (by omega))
      (ν.bivariatePolySize.val_prod_le_add hG (ν.doubleCoverPoly.polySize_X_le_iterate hG (i := i + 9)) (hN _))

private theorem specialized_dvd_weighted_equation (c : σ.Γ) :
    RectangleRepresentation.baseEquation (fun l => π (x l)) ∣
      σ.evalHomogenizedNumerator (RectangleRepresentation.baseNumerator (fun l => π (x l))) c σ.chartDegree2 (RectangleRepresentation.equation2 (fun l => π (x l)) c) := by
  have hE : ∀ c, ν.bivariatePolySize.size (RectangleRepresentation.equation2 x c) ≤ G^[i + 10] b := hσ.size_equation_le hG hx
  refine dvd_transfer_of_natural hG (i := i + 18) (h.dropUnit hG (by omega)) (equation_natural σ.baseChart)
    (RectangleRepresentation.chartHomogenization_natural (fun t => coordinateNumerator_natural σ.baseChart t) (equation_natural c) c σ.chartDegree2)
    (RectangleRepresentation.equation_monic x _) (hG.up (hE _) (by omega)) ?_ (H.eqn c)
  exact RectangleRepresentation.size_chartHomogenization_le hG (hσ.size_coordinateNumerator_le hG hx σ.baseChart) c (hG.up (hσ.plane_degree_le_iterate hG) (by omega)) (hE c)

private theorem numerator_congruence (c : σ.Γ) (t : σ.coefficientSpace) :
    σ.IsChartTransition (RectangleRepresentation.equation2 (fun l => π (x l))) (RectangleRepresentation.baseNumerator (fun l => π (x l))) c (σ.wt t)
      (RectangleRepresentation.baseNumerator (fun l => π (x l)) t) (RectangleRepresentation.chartNumerator (fun l => π (x l)) c t) := by
  have hMapRho : RectangleRepresentation.equation2 (fun l => ρ (x l)) = fun c => (RectangleRepresentation.equation2 x c).map (mapRingHom ρ) :=
    funext fun c => RectangleRepresentation.equation_map2 ρ x c
  have hNumMapRho : RectangleRepresentation.baseNumerator (fun l => ρ (x l)) = fun t => (RectangleRepresentation.baseNumerator x t).map (mapRingHom ρ) :=
    funext fun t => RectangleRepresentation.coordinateNumerator_map ρ x _ t
  have hMapPi : RectangleRepresentation.equation2 (fun l => π (x l)) = fun c => (RectangleRepresentation.equation2 x c).map (mapRingHom π) :=
    funext fun c => RectangleRepresentation.equation_map2 π x c
  have hNumMapPi : RectangleRepresentation.baseNumerator (fun l => π (x l)) = fun t => (RectangleRepresentation.baseNumerator x t).map (mapRingHom π) :=
    funext fun t => RectangleRepresentation.coordinateNumerator_map π x _ t
  have H' := H.transition c t
  rw [hMapRho, hNumMapRho, RectangleRepresentation.coordinateNumerator_map] at H'
  rw [hMapPi, hNumMapPi, RectangleRepresentation.coordinateNumerator_map]
  exact (h.dropUnit hG (i := i + 50) (by omega)).transfer_polynomial_pair_relation hG (i := i + 10) (hσ.mono (hG.iterate_growth_le_tower (by omega) le_rfl))
    (RectangleRepresentation.equation_monic x _) (hσ.size_equation_le hG hx) (hσ.size_coordinateNumerator_le hG hx _) (hG.up (hσ.weight t) (by omega))
    (hσ.size_coordinateNumerator_le hG hx _ t) (hσ.size_coordinateNumerator_le hG hx c t) H'

private theorem specialized_dvd_cover_relation (k : Fin 2) (j : Fin 3) :
    RectangleRepresentation.baseEquation (fun l => π (x l)) ∣
      RectangleRepresentation.baseNumerator (fun l => π (x l)) (σ.s (σ.base k) j) ^ (4 * σ.chartDegree2 + 1) -
      ∑ k', σ.evalHomogenizedNumerator (RectangleRepresentation.baseNumerator (fun l => π (x l))) (σ.base k') (3 * σ.chartDegree2 + 1)
          (RectangleRepresentation.coverWitness (fun l => π (x l)) k j k') *
        (RectangleRepresentation.baseNumerator (fun l => π (x l)) (σ.s (σ.base k') 0) *
          σ.homogenizedDerivative (RectangleRepresentation.equation2 (fun l => π (x l))) (RectangleRepresentation.baseNumerator (fun l => π (x l))) (σ.base k')) := by
  have hE : ∀ c, ν.bivariatePolySize.size (RectangleRepresentation.equation2 x c) ≤ G^[i + 10] b := hσ.size_equation_le hG hx
  have hN : ∀ t, ν.bivariatePolySize.size (RectangleRepresentation.baseNumerator x t) ≤ G^[i + 10] b := hσ.size_coordinateNumerator_le hG hx σ.baseChart
  have hp : σ.chartDegree2 ≤ G^[i + 3] b := hσ.plane_degree_le_iterate hG
  have hSizeHom : ∀ c, ν.bivariatePolySize.size (σ.homogenizedDerivative (RectangleRepresentation.equation2 x) (RectangleRepresentation.baseNumerator x) c) ≤ G^[i + 24] b :=
    (hσ.mono (hG.iterate_growth_le_tower (by omega) le_rfl)).size_homogenizedDerivative_le hG hE hN
  have h3 : 3 * σ.chartDegree2 + 1 ≤ G^[i + 10] b :=
    hG.up (hG.add_one_le_iterate_succ (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num)) hp)) (by omega)
  refine dvd_transfer_of_natural hG (i := i + 28) (h.dropUnit hG (by omega)) (equation_natural σ.baseChart)
    (((coordinateNumerator_natural _ (σ.s (σ.base k) j)).pow (4 * σ.chartDegree2 + 1)).sub2 (IsNaturalBivariatePolynomial.sum2 Finset.univ fun k' _ =>
      (RectangleRepresentation.chartHomogenization_natural (fun t => coordinateNumerator_natural σ.baseChart t) (IsNaturalBivariatePolynomial.bivariateOfCoeffs2 fun q => .cover k j k' q)
        (σ.base k') (3 * σ.chartDegree2 + 1)).mul ((coordinateNumerator_natural _ (σ.s (σ.base k') 0)).mul (polarTerm_natural (σ.base k')))))
    (RectangleRepresentation.equation_monic x _) (hG.up (hE _) (by omega)) ?_ (H.cover k j)
  have hcard : (Finset.univ : Finset (Fin 2)).card ≤ G^[i + 26] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.le_iterate_add_two_of_le_thousand2 (by norm_num)
  refine ν.bivariatePolySize.scheme_sub_le_sum_pair hG (hG.up (ν.bivariatePolySize.twice_pow_le hG (hN _)
    (hG.up (hG.add_one_le_iterate_succ (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num)) hp)) (by omega))) (by omega))
    (ν.bivariatePolySize.val_sum_le_log_card hG hcard fun k' _ => ?_)
  exact ν.bivariatePolySize.val_prod_le_add hG
    (hG.up (RectangleRepresentation.size_chartHomogenization_le hG hN (σ.base k') h3 (hσ.size_coverWitness_le hG hx k j k')) (by omega))
    (ν.bivariatePolySize.val_prod_le_add hG (hG.up (hN _) (by omega)) (hSizeHom _))

private theorem baseRelation_holds : σ.infinityCoverCondition (RectangleRepresentation.equation2 (fun l => π (x l))) (RectangleRepresentation.baseNumerator (fun l => π (x l))) := by
  have hN : ∀ t, ν.bivariatePolySize.size (RectangleRepresentation.baseNumerator x t) ≤ G^[i + 10] b := hσ.size_coordinateNumerator_le hG hx σ.baseChart
  have hE : ν.bivariatePolySize.size (RectangleRepresentation.baseEquation x) ≤ G^[i + 10] b := hσ.size_equation_le hG hx _
  have hp : σ.chartDegree2 ≤ G^[i + 3] b := hσ.plane_degree_le_iterate hG
  have hn : ∀ {e : ℕ}, e ≤ 1000 → e ≤ G^[i + 10] b := fun he => hG.le_iterate_add_two_of_le_thousand2 (i := i + 8) he
  refine dvd_transfer_of_natural hG (i := i + 19) (h.dropUnit hG (by omega)) (equation_natural σ.baseChart)
    (((coordinateNumerator_natural _ (σ.s (σ.base 1) 0)).pow 19).sub2
      (((coordinateNumerator_natural _ (σ.inf 0)).mul ((coordinateNumerator_natural _ (σ.s σ.baseChart 0)).pow 9)).add
        ((coordinateNumerator_natural _ (σ.inf 1)).mul (((coordinateNumerator_natural _ (σ.s σ.baseChart 0)).pow 8).mul
          ((equation_natural σ.baseChart).derivative2.pow (4 * σ.chartDegree2))))))
    (RectangleRepresentation.equation_monic x _) (hG.up hE (by omega)) ?_ H.inf
  exact ν.bivariatePolySize.scheme_sub_le_sum_pair hG (hG.up (ν.bivariatePolySize.twice_pow_le hG (hN _) (hn (by norm_num))) (by omega))
    (hG.up (ν.bivariatePolySize.val_add_le hG
      (hG.up (ν.bivariatePolySize.val_prod_le_add hG (hG.up (hN _) (by omega)) (ν.bivariatePolySize.twice_pow_le hG (hN _) (hn (by norm_num))))
        (by omega))
      (ν.bivariatePolySize.val_prod_le_add hG (hG.up (hN _) (by omega)) (ν.bivariatePolySize.val_prod_le_add hG
        (hG.up (ν.bivariatePolySize.twice_pow_le hG (hN _) (hn (by norm_num))) (by omega))
        (ν.bivariatePolySize.twice_pow_le hG (ν.doubleCoverPoly.size_derivative_le_iterate hG hE)
          (hG.up (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 1) (by norm_num)) hp) (by omega))))))
      (by omega))

end Core

theorem BoundedKernelInclusion.transfer_core (h : BoundedKernelInclusion ν (G^[i + 60] b) π ρ) (hσ : σ.PolynomialSizeBound (G^[i] b)) {x : σ.ChartParameterIndex → R}
    (hx : ∀ l, ν.size (x l) ≤ G^[i] b) (H : RectangleRepresentation.Core fun l => ρ (x l)) : RectangleRepresentation.Core fun l => π (x l) :=
  ⟨irred_dualPairing hG h hσ hx H, equation_dvd_wronskian hG h hσ hx H, nonzero_dualPairing hG h hσ hx H, (specialized_dvd_coordinate_relations hG h hσ hx H).1,
    (specialized_dvd_coordinate_relations hG h hσ hx H).2, specialized_dvd_weighted_equation hG h hσ hx H, numerator_congruence hG h hσ hx H, specialized_dvd_cover_relation hG h hσ hx H,
    baseRelation_holds hG h hσ hx H⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
