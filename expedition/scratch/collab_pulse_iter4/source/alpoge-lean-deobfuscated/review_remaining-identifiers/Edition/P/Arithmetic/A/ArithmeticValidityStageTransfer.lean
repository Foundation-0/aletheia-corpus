/- Reading edition
Shows that powers preserve prescribed monic degrees and transfers arithmetic data validity
between ring maps satisfying a bounded stage condition.
-/

module
public import P.Arithmetic.C.ChartBranchSizeBounds
public import P.Arithmetic.S.StageIndexTransfersPolynomialFacts
public import P.Arithmetic.A.ArithmeticDataDescentAndValidity

@[expose] public section

noncomputable section

open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

private theorem monic_of_degree_pow {T : Type} [CommRing T] {n : ℕ} {q : T[X]} (h : MonicOfDegree n q) (e : ℕ) :
    MonicOfDegree (n * e) (q ^ e) := by
  refine ⟨?_, ?_⟩
  · rw [mul_comm, coeff_pow_of_natDegree_le h.2, h.1, one_pow]
  · exact natDegree_pow_le.trans ((Nat.mul_le_mul_left e h.2).trans_eq (mul_comm e n))

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : RingSize2 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {s : WeightedBasisSetup}
include hG

theorem BoundedKernelInclusion.arithmetic_data_valid_of_stage (h : BoundedKernelInclusion ν (G^[i + 60] b) π ρ) (hs : s.PolynomialSizeBound (G^[i] b)) {u : ChartBranchData s R}
    (hu : u.PolynomialSizeBound ν (G^[i] b)) {P : RationalEquationData R} (hP : P.PolynomialSizeBound ν (G^[i] b)) {c c' : s.σ.Γ} {e : ℕ}
    (he : e ≤ G^[i] b) (H : (P.filtrationRingMap ρ).Valid2 (u.filtrationRingMap ρ) c c' e) :
    (P.filtrationRingMap π).Valid2 (u.filtrationRingMap π) c c' e := by
  have hpd : s.σ.chartDegree2 ≤ G^[i + 3] b := hs.model.plane_degree_le_iterate hG
  have hE (d : s.σ.Γ) : ν.bivariatePolySize.size (u.equation2 d) ≤ G^[i + 10] b := hu.size_equation_le hG hs d
  have hN (t : s.σ.coefficientSpace) : ν.bivariatePolySize.size (u.chartNumerator c t) ≤ G^[i + 10] b := hu.size_coordinateNumerator_le hG hs c t
  have hnorm : ν.doubleCoverPoly.size P.normalizedConstantCoeff ≤ G^[i + 2] b := hP.size_normalizedConstCoeff_le hG
  have hm : (u.equation2 c).Monic := RectangleRepresentation.equation_monic u.core c
  have hMapEquation {T : Type} [CommRing T] (f : R →+* T) :
      (u.filtrationRingMap f).equation2 = fun d => (u.equation2 d).map (mapRingHom f) :=
    funext (ChartBranchData.equation_map u f)
  have hMapNumerator {T : Type} [CommRing T] (f : R →+* T) :
      (u.filtrationRingMap f).chartNumerator c = fun t => (u.chartNumerator c t).map (mapRingHom f) :=
    funext (ChartBranchData.coordinate_numerator_map u f c)
  have hD {x : R[X][Y]} (hx : ν.bivariatePolySize.size x ≤ G^[i + 40] b)
      (hd : (u.equation2 c).map (mapRingHom ρ) ∣ x.map (mapRingHom ρ)) :
      (u.equation2 c).map (mapRingHom π) ∣ x.map (mapRingHom π) :=
    (h.dropUnit hG (i := i + 50) (by omega)).bivariate_dvd_map_of_monic hG (i := i + 40) hm (hG.up (hE c) (by omega)) hx hd
  refine ⟨?_, ?_, ?_, ?_, ?_, fun j => ?_, ?_, ?_, ?_⟩
  ·
    have hx : ν.bivariatePolySize.size (u.chartNumerator c (s.σ.s c' 1) * P.den - u.chartNumerator c (s.σ.s c' 0) * P.num) ≤
        G^[i + 12] b :=
      ν.bivariatePolySize.scheme_sub_le_sum_pair hG (ν.bivariatePolySize.val_prod_le_add hG (hN _) (hG.up hP.den (by omega)))
        (ν.bivariatePolySize.val_prod_le_add hG (hN _) (hG.up hP.num (by omega)))
    have h1 := H.fraction
    rw [hMapEquation, hMapNumerator] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [RationalEquationData.filtrationRingMap] using h1)
    rw [hMapEquation, hMapNumerator]
    simpa [RationalEquationData.filtrationRingMap] using h2
  ·
    have h2 := (h.dropUnit hG (i := i + 3) (by omega)).coeffProduct_eq_one_map hG hP.poly8 hP.poly
      (by simpa [RationalEquationData.filtrationRingMap] using H.nonzero)
    simpa [RationalEquationData.filtrationRingMap] using h2
  ·
    have hDerivSize : ν.bivariatePolySize.size (derivative (u.equation2 c)) ≤ G^[i + 14] b := ν.doubleCoverPoly.size_derivative_le_iterate hG (hE c)
    have hx : ν.bivariatePolySize.size (derivative (u.equation2 c) ^ s.σ.chartDegree2 * P.leftPoly3 - C P.n) ≤
        G^[i + 17] b :=
      ν.bivariatePolySize.scheme_sub_le_sum_pair hG (ν.bivariatePolySize.val_prod_le_add hG (ν.bivariatePolySize.twice_pow_le hG hDerivSize (hG.up hpd (by omega)))
        (hG.up hP.leftPoly3 (by omega))) (ν.doubleCoverPoly.polySize_C_le_iterate hG (hG.up hP.poly (by omega)))
    have h1 := H.polar
    rw [hMapEquation] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [RationalEquationData.filtrationRingMap, derivative_map] using h1)
    rw [hMapEquation]
    simpa [RationalEquationData.filtrationRingMap, derivative_map] using h2
  ·
    have hw : ν.bivariatePolySize.size (weightedCurveOperator (u.equation2 c) P.den P.num) ≤ G^[i + 30] b :=
      ν.weighted_curve_operator_size_le hG (hE c) (hG.up hP.den (by omega)) (hG.up hP.num (by omega))
    have hp : ν.doubleCoverPoly.size (P.n * P.normalizedConstantCoeff ^ e) ≤ G^[i + 4] b :=
      ν.doubleCoverPoly.val_prod_le_add hG (hG.up hP.poly (by omega)) (ν.doubleCoverPoly.twice_pow_le hG hnorm (hG.up he (by omega)))
    have hx : ν.bivariatePolySize.size (weightedCurveOperator (u.equation2 c) P.den P.num * P.rightPoly3 -
        C (P.n * P.normalizedConstantCoeff ^ e)) ≤ G^[i + 32] b :=
      ν.bivariatePolySize.scheme_sub_le_sum_pair hG (ν.bivariatePolySize.val_prod_le_add hG hw (hG.up hP.rightPoly3 (by omega)))
        (ν.doubleCoverPoly.polySize_C_le_iterate hG (hG.up hp (by omega)))
    have h1 := H.wronskian
    rw [hMapEquation, RationalEquationData.normalized_constant_coeff_map] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [RationalEquationData.filtrationRingMap, weightedCurveOperator_map] using h1)
    rw [hMapEquation, RationalEquationData.normalized_constant_coeff_map]
    simpa [RationalEquationData.filtrationRingMap, weightedCurveOperator_map] using h2
  ·
    have h2 := ((h.dropUnit hG (i := i + 3) (by omega)).doubleCoverPoly hG (i := i + 2)).monicOfDegree_map hG (i := i) hP.eqn
      (by simpa [RationalEquationData.filtrationRingMap] using H.equation3)
    simpa [RationalEquationData.filtrationRingMap] using h2
  ·
    have h2 := (h.dropUnit hG (i := i + 2) (by omega)).natDegree_le2 hG (i := i + 1) (ν.doubleCoverPoly.size_coeff_le_iterate hG hP.eqn j)
      (by simpa [RationalEquationData.filtrationRingMap, coeff_map] using H.coeffDegreeBound j)
    simpa [RationalEquationData.filtrationRingMap, coeff_map] using h2
  ·
    have hTermSize : ν.bivariatePolySize.size (s.σ.homogenizedDerivative u.equation2 (u.chartNumerator c) c') ≤ G^[i + 24] b :=
      (hs.model.mono (hG.iterate_growth_le_tower (by omega) le_rfl)).size_homogenizedDerivative_le hG hE hN c'
    have hx : ν.bivariatePolySize.size (∑ j ∈ Finset.range (s.σ.chartDegree2 + 1), C (P.χ.coeff j) *
        (u.chartNumerator c (s.σ.s c' 0) * s.σ.homogenizedDerivative u.equation2 (u.chartNumerator c) c') ^ j *
          u.chartNumerator c (s.σ.s c 0) ^ (s.σ.chartDegree2 * (s.σ.chartDegree2 - j))) ≤ G^[i + 29] b := by
      refine ν.bivariatePolySize.val_sum_le_log_card hG (hG.card_range_le_iterate (hG.up (hG.add_one_le_iterate_succ hpd) (by omega))) fun j hj => ?_
      have hj' : j ≤ G^[i + 25] b := hG.up (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj) |>.trans hpd) (by omega)
      have hk : s.σ.chartDegree2 * (s.σ.chartDegree2 - j) ≤ G^[i + 10] b :=
        hG.up ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (hG.val_prod_le_add hpd hpd)) (by omega)
      have hC : ν.bivariatePolySize.size (C (P.χ.coeff j)) ≤ G^[i + 26] b :=
        hG.up (ν.doubleCoverPoly.polySize_C_le_iterate hG (ν.doubleCoverPoly.size_coeff_le_iterate hG hP.eqn j)) (by omega)
      have hSizeBound := ν.bivariatePolySize.twice_pow_le hG (ν.bivariatePolySize.val_prod_le_add hG (hG.up (hN (s.σ.s c' 0)) (by omega)) hTermSize) hj'
      have hSizeAux := ν.bivariatePolySize.twice_pow_le hG (hN (s.σ.s c 0)) hk
      exact ν.bivariatePolySize.val_prod_le_add hG (ν.bivariatePolySize.val_prod_le_add hG hC hSizeBound) (hG.up hSizeAux (by omega))
    have h1 := H.eqn
    rw [hMapEquation, hMapNumerator] at h1
    have h2 := hD (hG.up hx (by omega))
      (by simpa [RationalEquationData.filtrationRingMap, Polynomial.map_sum, RectangleRepresentation.homogenizedDerivative_map] using h1)
    rw [hMapEquation, hMapNumerator]
    simpa [RationalEquationData.filtrationRingMap, Polynomial.map_sum, RectangleRepresentation.homogenizedDerivative_map] using h2
  ·
    have h1 := H.chartCoeff2
    rw [RationalEquationData.normalized_constant_coeff_map] at h1
    rw [RationalEquationData.normalized_constant_coeff_map]
    exact (h.dropUnit hG (i := i + 4) (by omega)).monicOfDegree_map hG (i := i + 2) hnorm h1
  ·
    have h1 := H.hCoeffDvd2
    have hmn := H.chartCoeff2
    rw [RationalEquationData.normalized_constant_coeff_map] at h1 hmn
    have hn : s.σ.chartDegree2 * s.σ.chartDegree2 * e ≤ G^[i + 5] b :=
      hG.val_prod_le_add (hG.val_prod_le_add hpd hpd) (hG.up he (by omega))
    have hq : ν.doubleCoverPoly.size (P.normalizedConstantCoeff ^ e) ≤ G^[i + 5] b :=
      hG.up (ν.doubleCoverPoly.twice_pow_le hG hnorm (hG.up he (by omega))) (by omega)
    have hr : ν.doubleCoverPoly.size (1 - P.a * P.n) ≤ G^[i + 5] b :=
      hG.up (ν.doubleCoverPoly.scheme_sub_le_sum_pair hG (ν.doubleCoverPoly.one_le_bound3 hG) (ν.doubleCoverPoly.val_prod_le_add hG hP.inverse hP.poly)) (by omega)
    have h2 := (h.dropUnit hG (i := i + 19) (by omega)).dvd_map_of_monicOfDegree hG (i := i + 5)
      (by rw [Polynomial.map_pow]; exact monic_of_degree_pow hmn e) hn hq hr
      (by simpa [RationalEquationData.filtrationRingMap] using h1)
    rw [RationalEquationData.normalized_constant_coeff_map]
    simpa [RationalEquationData.filtrationRingMap] using h2

end ArithmeticCore.FrobeniusProjectiveFiltration
