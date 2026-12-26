/- Reading edition
Bounds sizes of polynomial coefficients, small powers, and every element of the selective
stacks and convolution values from chart tables, in terms of iterated growth function
values.
-/

module
public import P.Arithmetic.C.ChartBranchSizeBounds

@[expose] public section

noncomputable section

open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {R : Type} [CommRing R] {ν : RingSize2 R} {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {s : WeightedBasisSetup} {ψ φ : Type}
include hG

theorem RingSize2.size_coeff_le {q : R[X]} (hq : ν.doubleCoverPoly.size q ≤ G^[i] b) {z : R} (hz : z ∈ coeffRange q) :
    ν.size z ≤ G^[i + 1] b := by
  obtain ⟨k, rfl⟩ := hz
  exact ν.size_coeff_le_iterate hG hq k

theorem RingSize2.size_bivariate_coeff_le {q : R[X][Y]} (hq : ν.bivariatePolySize.size q ≤ G^[i] b) {z : R} (hz : z ∈ bivariateCoeffSet q) :
    ν.size z ≤ G^[i + 2] b := by
  obtain ⟨⟨k, l⟩, rfl⟩ := hz
  exact ν.size_coeff_le_iterate hG (ν.doubleCoverPoly.size_coeff_le_iterate hG hq l) k

private theorem size_pow_le_of_le_one {x : R} {n : ℕ} (hx : ν.size x ≤ G^[i] b) (hn : n ≤ 1) :
    ν.size (x ^ n) ≤ G^[i + 2] b :=
  ν.twice_pow_le hG (i := i + 1) (hG.up hx (by omega)) (hn.trans hG.one_le_bound3)

theorem ScaledChartTables.PolynomialSizeBound.selectiveStack_size_le {t : ScaledChartTables s φ R} {u : ChartBranchData s R} (ht : t.PolynomialSizeBound ν (G^[i] b))
    (hu : u.PolynomialSizeBound ν (G^[i] b)) (c : LineSelection s φ) (f : φ) : ∀ z ∈ t.selectiveStack c u f, ν.size z ≤ G^[i + 3] b := by
  intro z hz
  simp only [ScaledChartTables.selectiveStack, EquationTraceTable.constraintCoeffs, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
  rcases hz with rfl | ⟨η, -, ⟨c', hz⟩ | ⟨γ, hz⟩⟩
  · exact hG.up (size_pow_le_of_le_one hG hu.scale33 (c.hBoundOne6 f)) (by omega)
  · exact hG.up (RingSize2.size_bivariate_coeff_le hG ((ht.table f η).eqn c') hz) (by omega)
  · exact hG.up (RingSize2.size_coeff_le hG ((ht.table f η).trace γ) hz) (by omega)

theorem RationalEquationData.PolynomialSizeBound.selectiveStack_size_le {P : RationalEquationData R} {u : ChartBranchData s R} (hP : P.PolynomialSizeBound ν (G^[i] b))
    (hu : u.PolynomialSizeBound ν (G^[i] b)) (hs : s.PolynomialSizeBound (G^[i] b)) (A : s.σ.Γ) {e : ℕ} (he : e ≤ G^[i] b) :
    ∀ z ∈ P.selectiveStack u A e, ν.size z ≤ G^[i + 22] b := by
  intro z hz
  have hE := ChartBranchData.PolynomialSizeBound.size_equation_le hG hu hs A
  simp only [RationalEquationData.selectiveStack, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion, or_assoc] at hz
  rcases hz with rfl | h | h | h | h | h | h | h | h | ⟨k, h⟩
  · exact hG.up hu.U (by omega)
  · exact hG.up (RingSize2.size_bivariate_coeff_le hG hE h) (by omega)
  · exact hG.up (RingSize2.size_bivariate_coeff_le hG hP.num h) (by omega)
  · exact hG.up (RingSize2.size_bivariate_coeff_le hG hP.den h) (by omega)
  · exact hG.up (RingSize2.size_bivariate_coeff_le hG hP.leftPoly3 h) (by omega)
  · exact hG.up (RingSize2.size_bivariate_coeff_le hG hP.rightPoly3 h) (by omega)
  · exact hG.up (RingSize2.size_coeff_le hG hP.poly h) (by omega)
  · exact hG.up (RingSize2.size_coeff_le hG hP.inverse h) (by omega)
  · have hN := ν.doubleCoverPoly.twice_pow_le hG (i := i + 2) (RationalEquationData.PolynomialSizeBound.size_normalizedConstCoeff_le hG hP) (hG.up he (by omega))
    exact hG.up (RingSize2.size_coeff_le hG hN h) (by omega)
  · have hM := ν.doubleCoverPoly.mod_by_monic_size_le hG (ChartBranchData.PolynomialSizeBound.size_coordinateNumerator_le hG hu hs A (s.basis k)) hE
    exact hG.up (RingSize2.size_bivariate_coeff_le hG hM h) (by omega)

theorem LineClassChart.PolynomialSizeBound.selectiveStack_size_le {t : LineClassChart s φ R} (ht : t.PolynomialSizeBound ν (G^[i] b)) (c : LineClassSelection s φ) (f : φ) :
    ∀ z ∈ t.selectiveStack c f, ν.size z ≤ G^[i + 3] b := by
  intro z hz
  simp only [LineClassChart.selectiveStack, Set.mem_union, Set.mem_range] at hz
  rcases hz with (hz | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact ScaledChartTables.PolynomialSizeBound.selectiveStack_size_le hG ht.classes ht.base c.toLineSelection f z hz
  · exact hG.up (ht.quotient f a) (by omega)
  · exact hG.up (ht.matrix f a) (by omega)

theorem LineClassChart.PolynomialSizeBound.size_convolve_matrix_le {t : LineClassChart s φ R} (ht : t.PolynomialSizeBound ν (G^[i] b)) (c : LineClassSelection s φ) (f : φ) :
    ν.size (t.convolveMatrix c f) ≤ G^[i + 3] b :=
  ν.val_prod_le_add hG (i := i + 2) (hG.up ht.base.invU (by omega)) (size_pow_le_of_le_one hG ht.base.scale33 (c.hBoundOne6 f))

theorem ChartPairTables.PolynomialSizeBound.size_small_le {t : ChartPairTables s ψ φ R} (ht : t.PolynomialSizeBound ν (G^[i] b)) (c : ChartPairSelection s ψ φ) (f : φ) :
    ν.size (t.small c f) ≤ G^[i] b :=
  ν.size_ite_le hG ht.base.U ht.base.invU

theorem ChartPairTables.PolynomialSizeBound.selectiveStack_size_le {t : ChartPairTables s ψ φ R} (ht : t.PolynomialSizeBound ν (G^[i] b)) (hs : s.PolynomialSizeBound (G^[i] b))
    {c : ChartPairSelection s ψ φ} (hc : c.PolynomialSizeBound (G^[i] b)) (f : ψ ⊕ φ) : ∀ z ∈ t.selectiveStack c f, ν.size z ≤ G^[i + 22] b := by
  intro z hz
  rcases f with f | f
  · exact RationalEquationData.PolynomialSizeBound.selectiveStack_size_le hG (ht.pair f) ht.base hs (c.first f) hc.power z hz
  · simp only [ChartPairTables.selectiveStack, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range, or_assoc] at hz
    rcases hz with rfl | h | ⟨q, -, rfl⟩ | ⟨⟨k, l⟩, rfl⟩ | ⟨⟨k, l⟩, rfl⟩
    · exact hG.up (ChartPairTables.PolynomialSizeBound.size_small_le hG ht c f) (by omega)
    · exact hG.up (ScaledChartTables.PolynomialSizeBound.selectiveStack_size_le hG ht.classes ht.base c.toLineSelection f z h) (by omega)
    · exact hG.up (ChartBranchData.PolynomialSizeBound.size_branch_ratio_le_iterate hG ht.base q) (by omega)
    · exact hG.up (ht.part f k l) (by omega)
    · exact hG.up (ht.complement2 f k l) (by omega)

theorem ChartPairTables.PolynomialSizeBound.size_convolve_matrix_le {t : ChartPairTables s ψ φ R} (ht : t.PolynomialSizeBound ν (G^[i] b)) (c : ChartPairSelection s ψ φ)
    (f : ψ ⊕ φ) : ν.size (t.convolveMatrix c f) ≤ G^[i + 3] b := by
  rcases f with f | f
  · exact hG.up ht.base.invU (by omega)
  · have h₁ : ν.size (t.large c f) ≤ G^[i + 2] b := hG.up (ν.size_ite_le hG ht.base.invU ht.base.U) (by omega)
    exact ν.val_prod_le_add hG (i := i + 2) h₁ (size_pow_le_of_le_one hG ht.base.scale33 (c.hBoundOne6 f))

end ArithmeticCore.FrobeniusProjectiveFiltration
