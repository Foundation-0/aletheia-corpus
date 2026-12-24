/- Reading edition
Uses coefficient and degree bounds to construct representatives in filtration level kp for
weighted expressions of weight p + 1 across Witt frame realizations.
-/

module
public import P.Arithmetic.W.WittRemainderBasisPairings
public import P.Arithmetic.W.WittRemainderFiltrationBounds

@[expose] public section

noncomputable section

open AuxiliaryTheory coordinateData.V FunctionFields Polynomial IntermediateField Module ArithmeticCore.FrobeniusProjectiveFiltration.WittTwo
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {s : WeightedBasisSetup} {A : Type} [CommRing A] {b : ChartBranchData s A} {P : RationalEquationData A} {c c' : s.σ.Γ} {e : ℕ}

private def sumPartialDegrees (Q : A[X][Y]) : ℕ := Q.natDegree + Q.support.sup fun j => (Q.coeff j).natDegree

private theorem nat_degree_le_bivariate_degree_bound (Q : A[X][Y]) : Q.natDegree ≤ sumPartialDegrees Q := Nat.le_add_right _ _

private theorem coeff_degree_le_bivariate_bound (Q : A[X][Y]) (j : ℕ) : (Q.coeff j).natDegree ≤ sumPartialDegrees Q := by
  by_cases hj : j ∈ Q.support
  · exact (Finset.le_sup (f := fun j => (Q.coeff j).natDegree) hj).trans (Nat.le_add_left _ _)
  · rw [Polynomial.notMem_support_iff.1 hj, natDegree_zero]
    exact Nat.zero_le _

private theorem bounded_bivariate_map_of_coeff_mem {T : Type} [CommRing T] {Φ : RingBifiltration T} {d : ℕ} {Z : Set A} {f : A →+* T}
    (hf : ∀ a ∈ Z, f a ∈ Φ.F d 0) {Q : A[X][Y]} (hQ : bivariateCoeffSet Q ⊆ Z) (hd : sumPartialDegrees Q ≤ d) :
    Φ.isBoundedBivariate d (Q.map (mapRingHom f)) := by
  refine ⟨natDegree_map_le.trans ((nat_degree_le_bivariate_degree_bound Q).trans hd), fun j => ⟨?_, fun i => ?_⟩⟩
  · rw [coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans ((coeff_degree_le_bivariate_bound Q j).trans hd)
  · rw [coeff_map, coe_mapRingHom, coeff_map]
    exact hf _ (hQ ⟨(i, j), rfl⟩)

private theorem bounded_bivariate_const_of_coeff_mem {T : Type} [CommRing T] {Φ : RingBifiltration T} {d : ℕ} {Z : Set A} {f : A →+* T}
    (hf : ∀ a ∈ Z, f a ∈ Φ.F d 0) {q : A[X]} (hq : coeffRange q ⊆ Z) (hd : q.natDegree ≤ d) :
    Φ.isBoundedBivariate d (C (q.map f)) :=
  RingBifiltration.isBoundedBivariate_C (natDegree_map_le.trans hd) fun i => by
    rw [coeff_map]
    exact hf _ (hq ⟨i, rfl⟩)

theorem RationalEquationData.Valid2.exists_homogeneous_chart_numerator (h : P.Valid2 b c c' e) (he : 0 < e) :
    ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (i j : WeightedBasisIndex s.σ.g) (m : ℕ), i.1.1 * m + j.1.1 = p + 1 →
      ∃ r ∈ weightedLevel p (P.selectiveStack b c e) (k * p), ∀ (x : WittPoint p A) (C : WittChartRealization b x),
        C.basisPairing i j m = r x := by
  classical
  set N : WeightedBasisIndex s.σ.g → A[X][Y] := fun i => b.chartNumerator c (s.basis i) %ₘ b.equation2 c with hN
  set d : ℕ := 1 + sumPartialDegrees (b.equation2 c) + sumPartialDegrees P.num + sumPartialDegrees P.den + sumPartialDegrees P.leftPoly3 +
    sumPartialDegrees P.rightPoly3 + P.n.natDegree + (P.normalizedConstantCoeff ^ e).natDegree + P.a.natDegree +
      ∑ i, sumPartialDegrees (N i) with hd
  have hRowDegLe : ∀ i, sumPartialDegrees (N i) ≤ d := fun i => by
    have := Finset.single_le_sum (f := fun i => sumPartialDegrees (N i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hDPos : 1 ≤ d := by omega
  clear_value d
  refine ⟨14 * (d * (d + 1) ^ 2) + 1, fun p _ i j m hm => ?_⟩
  set Z := P.selectiveStack b c e with hZDef
  by_cases hNonzero : IsEmpty (WittPoint p A)
  · exact ⟨0, zero_mem _, fun x => hNonzero.elim x⟩
  have : Nonempty (WittPoint p A) := not_isEmpty_iff.1 hNonzero
  obtain ⟨g, hg0, hg1, hgt⟩ := exists_universal_wittTwo_eval p A
  set Φ := wittEvaluationFiltration p Z with hΦ
  have hZ2 : ∀ {Q : A[X][Y]}, bivariateCoeffSet Q ⊆ bivariateCoeffSet (b.equation2 c) ∪ bivariateCoeffSet P.num ∪ bivariateCoeffSet P.den ∪
      bivariateCoeffSet P.leftPoly3 ∪ bivariateCoeffSet P.rightPoly3 ∪ coeffRange P.n ∪ coeffRange P.a ∪
        coeffRange (P.normalizedConstantCoeff ^ e) ∪ ⋃ i, bivariateCoeffSet (b.chartNumerator c (s.basis i) %ₘ b.equation2 c) → bivariateCoeffSet Q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have hSupport : ∀ {q : A[X]}, coeffRange q ⊆ bivariateCoeffSet (b.equation2 c) ∪ bivariateCoeffSet P.num ∪ bivariateCoeffSet P.den ∪
      bivariateCoeffSet P.leftPoly3 ∪ bivariateCoeffSet P.rightPoly3 ∪ coeffRange P.n ∪ coeffRange P.a ∪
        coeffRange (P.normalizedConstantCoeff ^ e) ∪ ⋃ i, bivariateCoeffSet (b.chartNumerator c (s.basis i) %ₘ b.equation2 c) → coeffRange q ⊆ Z :=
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
  set D := P.wittRemainderData b c e g with hDDef
  have hG : D.G.Monic := (RectangleRepresentation.equation_monic b.core c).map _
  have hm' : D.m.Monic := (h.chartCoeff2.monic3.pow e).map _
  have hD : D.isBoundedBivariate Φ d := by
    refine ⟨bounded_bivariate_map_of_coeff_mem hgMem (hZ2 ?_) (by omega), bounded_bivariate_map_of_coeff_mem hgMem (hZ2 ?_) (by omega),
      bounded_bivariate_map_of_coeff_mem hgMem (hZ2 ?_) (by omega), bounded_bivariate_const_of_coeff_mem hZc (hSupport ?_) (by omega),
      bounded_bivariate_const_of_coeff_mem hZc (hSupport ?_) (by omega), bounded_bivariate_const_of_coeff_mem hZc (hSupport ?_) (by omega),
      bounded_bivariate_map_of_coeff_mem hZc (hZ2 ?_) (by omega)⟩ <;> intro a ha <;> simp only [Set.mem_union] <;> tauto
  have hFamily : ∀ i, Φ.isBoundedBivariate d ((N i).map (mapRingHom (residueEvaluation p))) := fun i =>
    bounded_bivariate_map_of_coeff_mem hLiftMem (hZ2 fun a ha => Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, ha⟩)) (hRowDegLe i)
  have hPb : Φ.isBoundedBivariate d (P.leftPoly3.map (mapRingHom (residueEvaluation p))) :=
    bounded_bivariate_map_of_coeff_mem hLiftMem (hZ2 fun a ha => by simp only [Set.mem_union]; tauto) (by omega)
  set B := (P.basisPairingPolynomial b c i j m (p + 1)).map (mapRingHom (residueEvaluation p)) with hBDef
  have hB : B ∈ (Φ.bivariateFiltration d).F (m * (d * (d + 1) ^ 2) + d * (d + 1) ^ 2 + (p + 1) * (d * (d + 1) ^ 2)) 0 := by
    have h1 := (Φ.bivariateFiltration d).mul_mem ((Φ.bivariateFiltration d).mul_mem ((Φ.bivariateFiltration d).pow_mem_scaled_span (hFamily i).mem_bivariateFiltration m)
      (hFamily j).mem_bivariateFiltration) ((Φ.bivariateFiltration d).pow_mem_scaled_span hPb.mem_bivariateFiltration (p + 1))
    rw [hBDef, RationalEquationData.basisPairingPolynomial, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_pow]
    exact (Φ.bivariateFiltration d).mem_of_le3 h1 (le_of_eq (by push_cast; ring)) (by simp)
  have hr := WittRemainderData.value_mem_filtration hD hG hm' hB (p + 1)
  have hp2 := (Fact.out : p.Prime).two_le
  have hFourLe : 4 ≤ i.1.1 := (Finset.mem_Icc.1 i.1.2).1
  have hMulLe : 4 * m ≤ p + 1 := (Nat.mul_le_mul_right m hFourLe).trans (by omega)
  have hmp : (m : ℤ) + p + 2 ≤ 4 * p := by omega
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have hr' : D.value2 B (p + 1) ∈ Φ.F ((14 * (d * (d + 1) ^ 2) * p : ℕ) : ℤ) 1 := by
    refine Φ.mem_of_le3 hr ?_ le_rfl
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hmp hD0]
  rw [hΦ, mem_wittEvaluationFiltration_iff] at hr'
  refine ⟨D.value2 B (p + 1), weighted_level_mono subset_rfl (le_of_eq (by ring)) hr', fun x C => ?_⟩
  rw [h.basis_pairing_eq_remainder_value he C hm]
  set ev := Pi.evalRingHom (fun _ : WittPoint p A => PrimeCoordinates.PrimeFieldClosure p) x with homogeneousEvaluation
  have hz : ev.comp (firstCoeff.comp g) = firstCoeff.comp x.truncatedRealization := by
    rw [x.firstCoeff_comp_truncatedRealization]
    refine RingHom.ext fun a => ?_
    simp [homogeneousEvaluation, hg0, WittPoint.residueMap8, WittVector.constantCoeff_apply]
  have hgx : (mapLattice ev).comp g = x.truncatedRealization := hgt x
  have hLatticeEq : D.mapLattice ev = P.wittRemainderData b c e x.truncatedRealization := by
    simp only [hDDef, WittRemainderData.mapLattice, RationalEquationData.wittRemainderData, mapWittCoeffs, Polynomial.map_map, mapRingHom_comp, hgx, hz]
  have hMapEq : B.map (mapRingHom ev) = (P.basisPairingPolynomial b c i j m (p + 1)).map (mapRingHom x.residueMap8) := by
    rw [hBDef, Polynomial.map_map, mapRingHom_comp]
    rfl
  change _ = ev (D.value2 B (p + 1))
  rw [WittRemainderData.map_value2 D hG hm' ev B (p + 1), hLatticeEq, hMapEq]

end ArithmeticCore.FrobeniusProjectiveFiltration
