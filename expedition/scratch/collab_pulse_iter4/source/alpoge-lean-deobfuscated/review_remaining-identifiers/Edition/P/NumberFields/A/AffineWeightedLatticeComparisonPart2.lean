/- Reading edition
Combines translated, growth and offset distance bounds with scale and mass estimates to
derive a lattice expression comparison for affine weighted systems.
-/

import P.NumberFields.W.WittDualityAndLatticeComparisonReductionsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.E.UniformDimensionBounds
open FiniteRankModel

namespace latticeExpressionComparisonBound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem rel_bound_of_pair (hUniformInput2 : translatedPairDistanceBound) (hWeightedEstimate : growthPairDistanceBound) (hPairEstimate3 : offsetPairDistanceBound) (S : AffineWeightedSystem dep) (hS : S.P.ε ≤ 1)
    {C₀ : ℝ} {t : CoordIndex dep → ℕ} (ht : S.GoodDegreeBlock t C₀) {Z : S.Ω.Sub Unit}
    {b : Submodule (PrimeFieldClosure2 S.p) (TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N)} (pair : IsTranslatedOrOriginalPair S Z b) :
    (S.X.exceptionalCell S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      ValuedLattice.dist2 (S.blockRelationSpace t Z) (S.partner t b) ≤ max (expandedGrowthError (coordIndexCard dep) C₀) (expandedOffsetError (coordIndexCard dep) C₀) * S.P.ε * S.X.relativeMass S.P := by
  rcases pair with ⟨y, T, Y, θ, hT, hY, rfl, rfl⟩ | pair
  · exact ⟨⟨le_sup_right, sup_le inf_le_left S.exceptional_le_main⟩,
      (hUniformInput2 dep C₀ S hS t ht y T Y θ hT hY).trans (relative_mass_error_mono S (le_max_left _ _))⟩
  · exact pair_interval_and_distance_bound hWeightedEstimate hPairEstimate3 dep C₀ S hS t ht Z b pair

end latticeExpressionComparisonBound

theorem lattice_expression_comparison_reduction : latticeExpressionComparisonReduction := by
  intro hInput hUniformInput2 hWeightedEstimate hPairEstimate3 hFifth hMassBound2 ι _ _ dep S hS α Z b x y hx hy
  have hD : errorConstant (coordIndexCard dep) = 6 * max (max (max (expandedGrowthError (coordIndexCard dep) (baseErrorConstant (coordIndexCard dep))) (expandedOffsetError (coordIndexCard dep) (baseErrorConstant (coordIndexCard dep))))
      (combinedError (coordIndexCard dep) (baseErrorConstant (coordIndexCard dep)))) (offsetError (coordIndexCard dep) (baseErrorConstant (coordIndexCard dep))) := rfl
  show _ ≤ errorConstant (coordIndexCard dep) * (atomCount x + atomCount y) * S.P.ε * S.X.relativeMass S.P
  rw [hD]
  set C := max (max (max (expandedGrowthError (coordIndexCard dep) (baseErrorConstant (coordIndexCard dep))) (expandedOffsetError (coordIndexCard dep) (baseErrorConstant (coordIndexCard dep))))
      (combinedError (coordIndexCard dep) (baseErrorConstant (coordIndexCard dep)))) (offsetError (coordIndexCard dep) (baseErrorConstant (coordIndexCard dep)))
  obtain ⟨t, ht⟩ := hInput dep S hS
  have hRange : ∀ a, IsTranslatedOrOriginalPair S (Z a) (b a) → (S.X.exceptionalCell S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      ValuedLattice.dist2 (S.blockRelationSpace t (Z a)) (S.partner t (b a)) ≤ C * S.P.ε * S.X.relativeMass S.P := fun a pa =>
    have hEstimate := latticeExpressionComparisonBound.rel_bound_of_pair hUniformInput2 hWeightedEstimate hPairEstimate3 S hS ht pa
    ⟨hEstimate.1, hEstimate.2.trans (relative_mass_error_mono S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have hRange2 : ∀ Z', S.X.exceptionalCell S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |relativeDimension (S.blockRelationSpace t Z') - (relativeDimension Z' - relativeDimension (S.X.exceptionalCell S.P))| ≤ C * S.P.ε * S.X.relativeMass S.P := fun Z' low high =>
    (hFifth dep _ S hS t ht Z' low high).trans (relative_mass_error_mono S (le_max_of_le_left (le_max_right _ _)))
  have mass := (hMassBound2 dep _ S hS t ht).trans (relative_mass_error_mono S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.relativeMass S.P)
  have hBound := abs_rel_eval_sub_le (f := S.blockRelationSpace t) (b := fun a => S.partner t (b a)) (fun Z _ => S.slice_inf t Z) hRange2
    (hx.mono fun a => hRange a) (hy.mono fun a => hRange a)
  have hErrBound := dimension_gain_error_le_total_error S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.relativeMass S.P := (abs_nonneg _).trans hErrBound
  have size : (1 : ℝ) ≤ atomCount x + atomCount y := by exact_mod_cast (one_le_atomCount x).trans (Nat.le_add_right ..)
  rw [S.rel_eval_partner] at hBound
  calc _ ≤ _ := abs_sub_le _ (dimensionGain (x.eval b) (y.eval b) * relativeDimension (S.degreeBlockSubspace t)) _
    _ ≤ 5 * (atomCount x + atomCount y) * (C * S.P.ε * S.X.relativeMass S.P) + (atomCount x + atomCount y) * (C * S.P.ε * S.X.relativeMass S.P) :=
      add_le_add hBound (hErrBound.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end ArithmeticCore.NumberFields
