/- Reading edition
Bounds sizes of auxiliary bivariate data and shows that valid arithmetic data yield, with
bounded degree, filtration elements realizing all Witt chart pairings uniformly in primes
p.
-/

module
public import P.Arithmetic.C.ChartBranchSizeBounds
public import P.Arithmetic.T.TrivialCoefficientSizeAndDegreeBounds
public import P.Arithmetic.U.UniformWittFiltrationRepresentatives
import all P.Arithmetic.U.UniformWittFiltrationRepresentatives

@[expose] public section

noncomputable section

open AuxiliaryTheory coordinateData.V FunctionFields Polynomial IntermediateField Module ArithmeticCore.FrobeniusProjectiveFiltration.WittTwo ArithmeticCore.V.Vojta
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {s : WeightedBasisSetup} {A : Type} [CommRing A] {u : ChartBranchData s A} {P : RationalEquationData A} {c c' : s.σ.Γ} {e : ℕ}
  {G : ℕ → ℕ} (hG : Good G) {i b : ℕ}
include hG

private theorem aux_size_le_iterate_two {l : ℕ} {Q : A[X][Y]} (hQ : (trivialSize A).bivariatePolySize.size Q ≤ G^[l] b) :
    sumPartialDegrees Q ≤ G^[l + 2] b := by
  have h1 : Q.natDegree ≤ G^[l] b := (trivialSize A).doubleCoverPoly.natDegree_le2 hG hQ
  have h2 : (Q.support.sup fun k => (Q.coeff k).natDegree) ≤ G^[l + 1] b := Finset.sup_le fun k _ => by
    have := (trivialSize A).doubleCoverPoly.size_coeff_le_iterate hG hQ k
    rwa [trivialSize_poly_eq_natDegree] at this
  exact hG.val_add_le (i := l + 1) (hG.up h1 (by omega)) h2

theorem RationalEquationData.Valid2.exists_bounded_witt_pairing_element (h : P.Valid2 u c c' e) (he₀ : 0 < e) (he : e ≤ G^[i] b)
    (hs : s.PolynomialSizeBound (G^[i] b)) (hu : u.PolynomialSizeBound (trivialSize A) (G^[i] b)) (hP : P.PolynomialSizeBound (trivialSize A) (G^[i] b)) :
    ∃ k ≤ G^[i + 50] b, ∀ (p : ℕ) [Fact p.Prime] (j j' : WeightedBasisIndex s.σ.g) (m : ℕ), j.1.1 * m + j'.1.1 = p + 1 →
      ∃ r ∈ weightedLevel p (P.selectiveStack u c e) (k * p), ∀ (x : WittPoint p A) (C : WittChartRealization u x),
        C.basisPairing j j' m = r x := by
  classical
  set N : WeightedBasisIndex s.σ.g → A[X][Y] := fun j => u.chartNumerator c (s.basis j) %ₘ u.equation2 c with hN
  have hE := hu.size_equation_le hG hs c
  have hRowDegreeN : ∀ j, sumPartialDegrees (N j) ≤ G^[i + 20] b := fun j =>
    aux_size_le_iterate_two hG ((trivialSize A).doubleCoverPoly.mod_by_monic_size_le hG (hu.size_coordinateNumerator_le hG hs c (s.basis j)) hE)
  have hEquationDegreeBound : sumPartialDegrees (u.equation2 c) ≤ G^[i + 20] b := hG.up (aux_size_le_iterate_two hG hE) (by omega)
  have hnum : sumPartialDegrees P.num ≤ G^[i + 20] b := hG.up (aux_size_le_iterate_two hG hP.num) (by omega)
  have hden : sumPartialDegrees P.den ≤ G^[i + 20] b := hG.up (aux_size_le_iterate_two hG hP.den) (by omega)
  have hpc : sumPartialDegrees P.leftPoly3 ≤ G^[i + 20] b := hG.up (aux_size_le_iterate_two hG hP.leftPoly3) (by omega)
  have hwc : sumPartialDegrees P.rightPoly3 ≤ G^[i + 20] b :=
    hG.up (aux_size_le_iterate_two hG hP.rightPoly3) (by omega)
  have hn : P.n.natDegree ≤ G^[i + 20] b := by
    have := hP.poly
    rw [trivialSize_poly_eq_natDegree] at this
    exact hG.up this (by omega)
  have ha : P.a.natDegree ≤ G^[i + 20] b := by
    have := hP.inverse
    rw [trivialSize_poly_eq_natDegree] at this
    exact hG.up this (by omega)
  have hpn : (P.normalizedConstantCoeff ^ e).natDegree ≤ G^[i + 20] b := by
    have := (trivialSize A).doubleCoverPoly.twice_pow_le hG (hP.size_normalizedConstCoeff_le hG) (hG.up he (by omega))
    rw [trivialSize_poly_eq_natDegree] at this
    exact hG.up this (by omega)
  have hOneLeIterate : 1 ≤ G^[i + 20] b := hG.one_le_bound3
  have hk : 14 * (G^[i + 20] b * (G^[i + 20] b + 1) ^ 2) + 1 ≤ G^[i + 50] b := by
    have h1 : G^[i + 20] b + 1 ≤ G^[i + 21] b := hG.add_one_le_iterate_succ le_rfl
    have h2 : (G^[i + 20] b + 1) ^ 2 ≤ G^[i + 22] b := by
      rw [sq]
      exact hG.val_prod_le_add h1 h1
    have h3 : G^[i + 20] b * (G^[i + 20] b + 1) ^ 2 ≤ G^[i + 23] b :=
      hG.val_prod_le_add (i := i + 22) (hG.up le_rfl (by omega)) h2
    have h4 : 14 * (G^[i + 20] b * (G^[i + 20] b + 1) ^ 2) ≤ G^[i + 24] b :=
      hG.val_prod_le_add (i := i + 23) (hG.le_iterate_add_two_of_le_thousand2 (i := i + 21) (by norm_num)) h3
    exact hG.up (hG.add_one_le_iterate_succ h4) (by omega)
  generalize G^[i + 20] b = d at hRowDegreeN hEquationDegreeBound hnum hden hpc hwc hn ha hpn hOneLeIterate hk
  refine ⟨14 * (d * (d + 1) ^ 2) + 1, hk, fun p _ j j' m hm => ?_⟩
  set Z := P.selectiveStack u c e with hZDef
  by_cases hNonzero : IsEmpty (WittPoint p A)
  · exact ⟨0, zero_mem _, fun x => hNonzero.elim x⟩
  have : Nonempty (WittPoint p A) := not_isEmpty_iff.1 hNonzero
  obtain ⟨g, hg0, hg1, hgt⟩ := exists_universal_wittTwo_eval p A
  set Φ := wittEvaluationFiltration p Z with hΦ
  have hZ2 : ∀ {Q : A[X][Y]}, bivariateCoeffSet Q ⊆ bivariateCoeffSet (u.equation2 c) ∪ bivariateCoeffSet P.num ∪ bivariateCoeffSet P.den ∪
      bivariateCoeffSet P.leftPoly3 ∪ bivariateCoeffSet P.rightPoly3 ∪ coeffRange P.n ∪ coeffRange P.a ∪
        coeffRange (P.normalizedConstantCoeff ^ e) ∪ ⋃ i, bivariateCoeffSet (u.chartNumerator c (s.basis i) %ₘ u.equation2 c) → bivariateCoeffSet Q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have hCoeffSubset : ∀ {q : A[X]}, coeffRange q ⊆ bivariateCoeffSet (u.equation2 c) ∪ bivariateCoeffSet P.num ∪ bivariateCoeffSet P.den ∪
      bivariateCoeffSet P.leftPoly3 ∪ bivariateCoeffSet P.rightPoly3 ∪ coeffRange P.n ∪ coeffRange P.a ∪
        coeffRange (P.normalizedConstantCoeff ^ e) ∪ ⋃ i, bivariateCoeffSet (u.chartNumerator c (s.basis i) %ₘ u.equation2 c) → coeffRange q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have hLiftMem : ∀ a ∈ Z, residueEvaluation p a ∈ Φ.F d 0 := fun a ha => by
    rw [hΦ, mem_wittEvaluationFiltration_iff]
    exact weighted_level_mono subset_rfl (by omega) (liftToZero_mem_evaluatedFiltration ha)
  have hZc : ∀ a ∈ Z, (firstCoeff.comp g) a ∈ Φ.F d 0 := fun a ha => by
    rw [RingHom.comp_apply, hg0]
    exact hLiftMem a ha
  have hgMem : ∀ a ∈ Z, g a ∈ (Φ.Estimates7 p).F d 0 := fun a ha => by
    refine RingBifiltration.mem_wittFiltration_iff.2 ⟨by rw [hg0]; exact hLiftMem a ha, ?_⟩
    rw [hg1, show ((p : ℤ) * d) = ((p * d : ℕ) : ℤ) by push_cast; ring, hΦ, mem_wittEvaluationFiltration_iff]
    exact weighted_level_mono subset_rfl (by nlinarith) (firstWittCoeff_mem_evaluatedFiltration ha)
  set D := P.wittRemainderData u c e g with hDDef
  have hGMonic : D.G.Monic := (RectangleRepresentation.equation_monic u.core c).map _
  have hm' : D.m.Monic := (h.chartCoeff2.monic3.pow e).map _
  have hD : D.isBoundedBivariate Φ d := by
    refine ⟨bounded_bivariate_map_of_coeff_mem hgMem (hZ2 ?_) (by omega), bounded_bivariate_map_of_coeff_mem hgMem (hZ2 ?_) (by omega),
      bounded_bivariate_map_of_coeff_mem hgMem (hZ2 ?_) (by omega), bounded_bivariate_const_of_coeff_mem hZc (hCoeffSubset ?_) (by omega),
      bounded_bivariate_const_of_coeff_mem hZc (hCoeffSubset ?_) (by omega), bounded_bivariate_const_of_coeff_mem hZc (hCoeffSubset ?_) (by omega),
      bounded_bivariate_map_of_coeff_mem hZc (hZ2 ?_) (by omega)⟩ <;> intro a ha <;> simp only [Set.mem_union] <;> tauto
  have hFamily : ∀ i, Φ.isBoundedBivariate d ((N i).map (mapRingHom (residueEvaluation p))) := fun i =>
    bounded_bivariate_map_of_coeff_mem hLiftMem (hZ2 fun a ha => Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, ha⟩)) (hRowDegreeN i)
  have hPb : Φ.isBoundedBivariate d (P.leftPoly3.map (mapRingHom (residueEvaluation p))) :=
    bounded_bivariate_map_of_coeff_mem hLiftMem (hZ2 fun a ha => by simp only [Set.mem_union]; tauto) (by omega)
  set B := (P.basisPairingPolynomial u c j j' m (p + 1)).map (mapRingHom (residueEvaluation p)) with hBDef
  have hB : B ∈ (Φ.bivariateFiltration d).F (m * (d * (d + 1) ^ 2) + d * (d + 1) ^ 2 + (p + 1) * (d * (d + 1) ^ 2)) 0 := by
    have h1 := (Φ.bivariateFiltration d).mul_mem ((Φ.bivariateFiltration d).mul_mem ((Φ.bivariateFiltration d).pow_mem_scaled_span (hFamily j).mem_bivariateFiltration m)
      (hFamily j').mem_bivariateFiltration) ((Φ.bivariateFiltration d).pow_mem_scaled_span hPb.mem_bivariateFiltration (p + 1))
    rw [hBDef, RationalEquationData.basisPairingPolynomial, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_pow]
    exact (Φ.bivariateFiltration d).mem_of_le3 h1 (le_of_eq (by push_cast; ring)) (by simp)
  have hr := WittRemainderData.value_mem_filtration hD hGMonic hm' hB (p + 1)
  have hp2 := (Fact.out : p.Prime).two_le
  have hFourLeJ : 4 ≤ j.1.1 := (Finset.mem_Icc.1 j.1.2).1
  have hMulLe : 4 * m ≤ p + 1 := (Nat.mul_le_mul_right m hFourLeJ).trans (by omega)
  have hmp : (m : ℤ) + p + 2 ≤ 4 * p := by omega
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have hr' : D.value2 B (p + 1) ∈ Φ.F ((14 * (d * (d + 1) ^ 2) * p : ℕ) : ℤ) 1 := by
    refine Φ.mem_of_le3 hr ?_ le_rfl
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hmp hD0]
  rw [hΦ, mem_wittEvaluationFiltration_iff] at hr'
  refine ⟨D.value2 B (p + 1), weighted_level_mono subset_rfl (le_of_eq (by ring)) hr', fun x C => ?_⟩
  rw [h.basis_pairing_eq_remainder_value he₀ C hm]
  set ev := Pi.evalRingHom (fun _ : WittPoint p A => PrimeCoordinates.PrimeFieldClosure p) x with homogeneousEvaluation
  have hz : ev.comp (firstCoeff.comp g) = firstCoeff.comp x.truncatedRealization := by
    rw [x.firstCoeff_comp_truncatedRealization]
    refine RingHom.ext fun a => ?_
    simp [homogeneousEvaluation, hg0, WittPoint.residueMap8, WittVector.constantCoeff_apply]
  have hgx : (mapLattice ev).comp g = x.truncatedRealization := hgt x
  have hMapDataEq : D.mapLattice ev = P.wittRemainderData u c e x.truncatedRealization := by
    simp only [hDDef, WittRemainderData.mapLattice, RationalEquationData.wittRemainderData, mapWittCoeffs, Polynomial.map_map, mapRingHom_comp, hgx, hz]
  have hMapBEq : B.map (mapRingHom ev) = (P.basisPairingPolynomial u c j j' m (p + 1)).map (mapRingHom x.residueMap8) := by
    rw [hBDef, Polynomial.map_map, mapRingHom_comp]
    rfl
  change _ = ev (D.value2 B (p + 1))
  rw [WittRemainderData.map_value2 D hGMonic hm' ev B (p + 1), hMapDataEq, hMapBEq]

end ArithmeticCore.FrobeniusProjectiveFiltration
