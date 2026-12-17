/- Reading edition
Combines size bounds on chart branch data to bound offsets, equations, coordinate
numerators, line restrictions, substitutions and auxiliary numerators by explicit iterates
of the growth function.
-/

module
public import P.Arithmetic.I.IteratedSizeBoundsForChartOperations
public import P.Arithmetic.A.ArithmeticTablePolynomialSizeBounds

@[expose] public section

noncomputable section

open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {R : Type} [CommRing R] {ν : RingSize2 R} {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {s : WeightedBasisSetup}
include hG

namespace ChartBranchData.PolynomialSizeBound

variable {t : ChartBranchData s R} (ht : t.PolynomialSizeBound ν (G^[i] b))
include ht

theorem size_branch_ratio_le_iterate (q : IndexQuadruple (Fin s.β.r)) : ν.size (t.branchDiffRatio q) ≤ G^[i + 2] b := by
  unfold ChartBranchData.branchDiffRatio ChartBranchData.value2 BranchSetup.branchValue
  exact ν.val_prod_le_add hG (ν.scheme_sub_le_sum_pair hG (ht.branch _) (ht.branch _)) (hG.up (ht.branch _) (by omega))

theorem size_line_offset_le_iterate (η : s.LineIndex) : ν.size (t.lineOffset η) ≤ G^[i] b := by
  cases η with
  | inl c => exact ν.size_zero_le_iterate hG
  | inr v => exact ht.branch _

theorem size_offset_le (η : s.LineIndex) : ν.size (t.lineScale η) ≤ G^[i + 1] b := by
  cases η with
  | inl c => exact ν.one_le_bound3 hG
  | inr v => exact ν.scheme_sub_le_sum_pair hG (ht.branch _) (ht.branch _)

theorem size_inverseOffset_le (η : s.LineIndex) : ν.size (t.inverseOffset η) ≤ G^[i] b := by
  cases η with
  | inl c => exact ν.one_le_bound3 hG
  | inr v => exact ht.branch _

variable (hs : s.PolynomialSizeBound (G^[i] b))
include hs

theorem size_equation_le (c : s.σ.Γ) : ν.bivariatePolySize.size (t.equation2 c) ≤ G^[i + 10] b :=
  hs.model.size_equation_le hG ht.core c

theorem size_coordinateNumerator_le (c : s.σ.Γ) (a : s.σ.coefficientSpace) : ν.bivariatePolySize.size (t.chartNumerator c a) ≤ G^[i + 10] b :=
  hs.model.size_coordinateNumerator_le hG ht.core c a

theorem size_restrictToLine_le (η : s.LineIndex) : ν.doubleCoverPoly.size (t.linePolynomial2 η) ≤ G^[i + 5] b := by
  cases η with
  | inl c => exact hG.up (ν.polySize_X_le_iterate hG (i := i)) (by omega)
  | inr v => exact hs.branch.size_branchPolynomial_le hG ht.branch

theorem size_coordinateSubstitution_le (η : s.LineIndex) : ν.doubleCoverPoly.size (t.coordPoly3 η) ≤ G^[i + 7] b := by
  unfold ChartBranchData.coordPoly3
  refine ν.doubleCoverPoly.val_prod_le_add hG (hG.up (ν.polySize_C_le_iterate hG (ht.size_inverseOffset_le hG η)) (by omega)) ?_
  exact ν.doubleCoverPoly.scheme_sub_le_sum_pair hG (ht.size_restrictToLine_le hG hs η) (hG.up (ν.polySize_C_le_iterate hG (ht.size_line_offset_le_iterate hG η)) (by omega))

theorem size_auxiliaryNumerator_le (η : s.LineIndex) : ν.bivariatePolySize.size (t.auxiliaryNumerator2 η) ≤ G^[i + 16] b := by
  cases η with
  | inl c =>
    simp only [ChartBranchData.auxiliaryNumerator2]
    have hd := ν.doubleCoverPoly.size_derivative_le_iterate hG (ht.size_equation_le hG hs c)
    exact hG.up (ν.bivariatePolySize.twice_pow_le hG hd (hG.up (hs.model.plane_degree_le_iterate hG) (by omega))) (by omega)
  | inr v =>
    simp only [ChartBranchData.auxiliaryNumerator2]
    have hSizeBound := ν.indexed_polynomial_size_le hG (hG.natCard_fin_le_iterate (hG.up hs.branch.values (show i ≤ i + 2 by omega)))
      (ht.size_branch_ratio_le_iterate hG) v
    have hc := ν.bounded_comp hG hSizeBound (ht.size_coordinateSubstitution_le hG hs (.inr v))
    exact hG.up (ν.doubleCoverPoly.polySize_C_le_iterate hG hc) (by omega)

theorem eventual_base_mem {sc : ExtendedBasisIndex s.σ.g → R} (hScaled8 : ∀ c, ν.size (sc c) ≤ G^[i] b) (η : s.LineIndex) :
    (t.eventual_base_mem sc η).PolynomialSizeBound ν (G^[i + 20] b) where
  equation2 := hG.up (ht.size_equation_le hG hs _) (by omega)
  poly := hG.up (ht.size_restrictToLine_le hG hs η) (by omega)
  centre := hG.up (ht.size_line_offset_le_iterate hG η) (by omega)
  radius := hG.up (ht.size_offset_le hG η) (by omega)
  inverseOffset := hG.up (ht.size_inverseOffset_le hG η) (by omega)
  denom := hG.up (ht.denom η) (by omega)
  num c := by
    have hC : ν.bivariatePolySize.size (C (C (sc c))) ≤ G^[i + 17] b :=
      hG.up (ν.doubleCoverPoly.polySize_C_le_iterate hG (ν.polySize_C_le_iterate hG (hScaled8 c))) (by omega)
    refine hG.up (ν.bivariatePolySize.val_prod_le_add hG hC ?_) (show i + 18 ≤ i + 20 by omega)
    rcases c with k | _ | _
    · have hw : k.1.1 ≤ G^[i + 10] b := hG.up (index_le_iterate2 hG hs.model.genus2 k.1) (by omega)
      have hp := ν.bivariatePolySize.twice_pow_le hG (hG.up (ht.numer3 η) (show i ≤ i + 10 by omega)) hw
      exact hG.up (ν.bivariatePolySize.val_prod_le_add hG (hG.up (ht.size_coordinateNumerator_le hG hs _ _) (by omega)) hp) (by omega)
    · exact hG.up (ν.doubleCoverPoly.polySize_X_le_iterate hG (i := i)) (by omega)
    · exact hG.up (ht.size_auxiliaryNumerator_le hG hs η) (by omega)
  weight c := hG.up (hs.generatorWeight_le_iterate hG c) (by omega)

end ChartBranchData.PolynomialSizeBound

theorem PlaneCoordinateData.PolynomialSizeBound.size_coordinateSubstitution_le {κ : Type} {L : PlaneCoordinateData κ R} (h : L.PolynomialSizeBound ν (G^[i] b)) :
    ν.doubleCoverPoly.size L.coordPoly3 ≤ G^[i + 2] b := by
  unfold PlaneCoordinateData.coordPoly3
  exact ν.doubleCoverPoly.val_prod_le_add hG (hG.up (ν.polySize_C_le_iterate hG h.inverseOffset) (by omega)) (ν.doubleCoverPoly.scheme_sub_le_sum_pair hG h.poly (ν.polySize_C_le_iterate hG h.centre))

theorem RationalEquationData.PolynomialSizeBound.size_normalizedConstCoeff_le {P : RationalEquationData R} (h : P.PolynomialSizeBound ν (G^[i] b)) :
    ν.doubleCoverPoly.size P.normalizedConstantCoeff ≤ G^[i + 2] b := by
  unfold RationalEquationData.normalizedConstantCoeff
  exact ν.doubleCoverPoly.val_prod_le_add hG (hG.up (ν.polySize_C_le_iterate hG h.lcInv) (by omega)) (ν.doubleCoverPoly.size_coeff_le_iterate hG h.eqn 0)

end ArithmeticCore.FrobeniusProjectiveFiltration
