/- Reading edition
Combines weighted region and dimension estimates to bound distances between block relation
spaces and their partners, then derives the relative dimension comparison for lattice
expressions.
-/

import P.Arithmetic.U.UniformDimensionComparisonStatements

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.UniformDimensionBounds
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

theorem growth_pair_bound_of_region_estimates : growthPairFromRegionEstimates := by
  intro hAbsBound5 hAux2 hHigh4
  intro ι _ _ dep C₀ S hε t h z T θ hT
  have hτ := WeightedRegionComparison.admissible_indicator_of_nonempty hT
  have wide : (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * 1 ≤ Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WittPolynomials.CoordIndex dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ with hThetaCondition
  have below := S.shifted_partner_le_slice h z T θ
  have hThetaComparison := WeightedRegionComparison.partner_mono S t (WeightedRegionComparison.weighted_dual_mono S z T (show θ' ≤ θ by linarith))
  have hPartnerComparison := ValuedLattice.valDist_triangle (S.blockRelationSpace t (S.translatedThresholdSub z T θ)) (S.partner t (S.translatedWeightAnnihilator z T θ')) (S.partner t (S.translatedWeightAnnihilator z T θ))
  rw [ValuedLattice.valDist_comm _ (S.partner t (S.translatedWeightAnnihilator z T θ')), ValuedLattice.valDist_of_le below, ValuedLattice.valDist_of_le hThetaComparison] at hPartnerComparison
  simp only [val_eq_dim, WeightedRegionComparison.dim_tensor_eq_finrank_mul, WeightedRegionComparison.finrank_weighted_dual_eq_count] at hPartnerComparison
  have len := (abs_le.1 (hAbsBound5 dep C₀ S hε t h _ (S.shift_constraint_bounds z T θ).1 (S.shift_constraint_bounds z T θ).2)).2
  have initialNodeLabel := S.shift_dim_gain_le_measure z T θ
  have flat := (abs_le.1 (WeightedRegionComparison.measure_real_near_const_density S (fun β => finsetIndicator (coordinatesOverSlots dep T) β)
    (θ + Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ))).2
  have cut := (WeightedRegionComparison.region_mass_mono S _ (c := θ + Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (hAux2 dep S _ θ' hτ)
  have low := WeightedRegionComparison.region_mass_le_count_mul_dim h hτ θ'
  have high := hHigh4 dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : expandedGrowthError (coordIndexCard dep) C₀ * S.P.ε * S.X.relativeMass S.P = combinedError (coordIndexCard dep) C₀ * S.P.ε * S.X.relativeMass S.P +
      20 * (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * S.P.ε * S.X.relativeMass S.P + eightBTimesGrowth (coordIndexCard dep) * S.P.ε * S.X.relativeMass S.P +
      weightedGrowthError (coordIndexCard dep) C₀ * S.P.ε * S.X.relativeMass S.P + 2 * (2 * |C₀| * S.P.ε * S.X.relativeMass S.P) := by
    simp only [expandedGrowthError, coordIndexCard]; ring
  show _ ≤ expandedGrowthError (coordIndexCard dep) C₀ * S.P.ε * S.X.relativeMass S.P
  rw [split]
  linarith

theorem offset_pair_bound_of_region_estimates : offsetPairFromDimensionEstimates := by
  intro hAbsBound5 hMassBound2 hHigh4
  intro ι _ _ dep C₀ S hε t h ω γ hω hGamma
  have hτ : WeightedRegionComparison.IsAdmissibleWeight fun β : WittPolynomials.CoordIndex dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, hGamma.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * 1 ≤ Fintype.card (WittPolynomials.CoordIndex dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (WittPolynomials.CoordIndex dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨hGamma.choose⟩)
  show _ ≤ expandedOffsetError (coordIndexCard dep) C₀ * S.P.ε * S.X.relativeMass S.P
  rw [ValuedLattice.valDist_comm, ValuedLattice.valDist_of_le (S.weighted_partner_le_slice h ω γ), val_eq_dim, val_eq_dim, WeightedRegionComparison.dim_tensor_eq_finrank_mul]
  have len := (abs_le.1 (hAbsBound5 dep C₀ S hε t h _ (S.weight_constraint_bounds ω γ).1 (S.weight_constraint_bounds ω γ).2)).2
  have initialNodeLabel := S.weight_dim_gain_le_sub_measure ω γ
  have flat := (abs_le.1 (WeightedRegionComparison.measure_real_near_const_density S (fun β => ω β.1.1) (γ - 1))).1
  have hLower := (abs_le.1 (hMassBound2 dep C₀ S hε t h)).1
  have dim := mul_le_mul_of_nonneg_right (WeightedRegionComparison.card_le_finrank_add_count S ω γ) (CompleteValuedLattice.val_nonneg (S.degreeBlockSubspace t))
  have high := hHigh4 dep C₀ S t h _ γ (γ - 1) hτ (by linarith)
  rw [val_eq_dim] at dim
  have split : expandedOffsetError (coordIndexCard dep) C₀ * S.P.ε * S.X.relativeMass S.P = combinedError (coordIndexCard dep) C₀ * S.P.ε * S.X.relativeMass S.P +
      20 * (Fintype.card (WittPolynomials.CoordIndex dep) : ℝ) * S.P.ε * S.X.relativeMass S.P + offsetError (coordIndexCard dep) C₀ * S.P.ε * S.X.relativeMass S.P +
      weightedGrowthError (coordIndexCard dep) C₀ * S.P.ε * S.X.relativeMass S.P := by
    simp only [expandedOffsetError, coordIndexCard]; ring
  rw [split]
  linarith

section Estimates21
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem truncated_dual_finrank_eq_card (S : AffineWeightedSystem dep) :
    Module.finrank (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N) = Fintype.card (LayeredIndex S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
theorem layered_index_card_pos (S : AffineWeightedSystem dep) : 0 < Fintype.card (LayeredIndex S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [WittPolynomials.dualIndexWeight] using S.N_pos⟩⟩
theorem dimension_gain_bounds (S : AffineWeightedSystem dep) (b b' : Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N)) :
    0 ≤ dimensionGain b b' ∧ dimensionGain b b' ≤ Fintype.card (LayeredIndex S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (PrimeFieldClosure2 S.p) b' : ℝ) ≤ Module.finrank (PrimeFieldClosure2 S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (PrimeFieldClosure2 S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (LayeredIndex S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq (truncated_dual_finrank_eq_card S))
  rw [dimensionGain]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (PrimeFieldClosure2 S.p) b')]
theorem dimension_gain_error_le_total_error (S : AffineWeightedSystem dep) (t : WittPolynomials.CoordIndex dep → ℕ)
    (b b' : Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N)) {e : ℝ}
    (total : |Fintype.card (LayeredIndex S.p dep S.P.N) * relativeDimension (S.degreeBlockSubspace t) - S.X.relativeMass S.P| ≤ e) :
    |dimensionGain b b' * relativeDimension (S.degreeBlockSubspace t) -
      S.X.relativeMass S.P * (dimensionGain b b' / Module.finrank (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (LayeredIndex S.p dep S.P.N) := Nat.cast_pos.2 (layered_index_card_pos S)
  obtain ⟨low, high⟩ := dimension_gain_bounds S b b'
  have factor : dimensionGain b b' * relativeDimension (S.degreeBlockSubspace t) - S.X.relativeMass S.P * (dimensionGain b b' / Fintype.card (LayeredIndex S.p dep S.P.N)) =
      dimensionGain b b' / Fintype.card (LayeredIndex S.p dep S.P.N) *
        (Fintype.card (LayeredIndex S.p dep S.P.N) * relativeDimension (S.degreeBlockSubspace t) - S.X.relativeMass S.P) := by
    field_simp
  rw [truncated_dual_finrank_eq_card S, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
theorem relative_mass_error_mono (S : AffineWeightedSystem dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.relativeMass S.P ≤ C' * S.P.ε * S.X.relativeMass S.P := by
  gcongr
  exacts [S.relativeMass_pos.le, S.ok.ε_pos.le]

theorem pair_interval_and_distance_bound (hWeightedEstimate : growthPairDistanceBound) (hPairEstimate3 : offsetPairDistanceBound) (dep : ι → ℕ) (C₀ : ℝ) (S : AffineWeightedSystem dep) (hS : S.P.ε ≤ 1)
    (t : WittPolynomials.CoordIndex dep → ℕ) (ht : S.GoodDegreeBlock t C₀) (Z : S.Ω.Sub Unit)
    (b : Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N)) (pair : S.Pair Z b) :
    (S.X.exceptionalCell S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      ValuedLattice.dist2 (S.blockRelationSpace t Z) (S.partner t b) ≤ max (expandedGrowthError (coordIndexCard dep) C₀) (expandedOffsetError (coordIndexCard dep) C₀) * S.P.ε * S.X.relativeMass S.P := by
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.shift_constraint_bounds z T θ, (hWeightedEstimate dep C₀ S hS t ht z T θ hT).trans (relative_mass_error_mono S (le_max_left _ _))⟩
  · exact ⟨S.weight_constraint_bounds ω γ, (hPairEstimate3 dep C₀ S hS t ht ω γ h₁ h₂).trans (relative_mass_error_mono S (le_max_right _ _))⟩
end Estimates21

theorem relative_bound_of_pair_estimates : relativeDimensionFromPairEstimates := by
  intro hAux hWeightedEstimate hPairEstimate3 hAbsBound5 hMassBound2
  intro ι _ _ dep S hS α Z b x y hx hy
  have hD : errorConstant (coordIndexCard dep) = 6 * max (max (max (expandedGrowthError (coordIndexCard dep) (baseErrorConstant (coordIndexCard dep))) (expandedOffsetError (coordIndexCard dep) (baseErrorConstant (coordIndexCard dep))))
      (combinedError (coordIndexCard dep) (baseErrorConstant (coordIndexCard dep)))) (offsetError (coordIndexCard dep) (baseErrorConstant (coordIndexCard dep))) := rfl
  show _ ≤ errorConstant (coordIndexCard dep) * (atomCount x + atomCount y) * S.P.ε * S.X.relativeMass S.P
  rw [hD]
  set C := max (max (max (expandedGrowthError (coordIndexCard dep) (baseErrorConstant (coordIndexCard dep))) (expandedOffsetError (coordIndexCard dep) (baseErrorConstant (coordIndexCard dep))))
      (combinedError (coordIndexCard dep) (baseErrorConstant (coordIndexCard dep)))) (offsetError (coordIndexCard dep) (baseErrorConstant (coordIndexCard dep))) with hC
  obtain ⟨t, ht⟩ := hAux dep S hS
  have hPairBounds : ∀ a, S.Pair (Z a) (b a) → (S.X.exceptionalCell S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      ValuedLattice.dist2 (S.blockRelationSpace t (Z a)) (S.partner t (b a)) ≤ C * S.P.ε * S.X.relativeMass S.P := fun a pa =>
    have hp := pair_interval_and_distance_bound hWeightedEstimate hPairEstimate3 dep _ S hS t ht _ _ pa
    ⟨hp.1, hp.2.trans (relative_mass_error_mono S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have hRange : ∀ Z', S.X.exceptionalCell S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |relativeDimension (S.blockRelationSpace t Z') - (relativeDimension Z' - relativeDimension (S.X.exceptionalCell S.P))| ≤ C * S.P.ε * S.X.relativeMass S.P := fun Z' h₁ h₂ =>
    (hAbsBound5 dep _ S hS t ht Z' h₁ h₂).trans (relative_mass_error_mono S (le_max_of_le_left (le_max_right _ _)))
  have mass := (hMassBound2 dep _ S hS t ht).trans (relative_mass_error_mono S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.relativeMass S.P)
  have hBound := abs_rel_eval_sub_le (f := S.blockRelationSpace t) (b := fun a => S.partner t (b a)) (fun Z _ => S.slice_inf t Z) hRange
    (hx.mono fun a => hPairBounds a) (hy.mono fun a => hPairBounds a)
  have hErrBound := dimension_gain_error_le_total_error S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.relativeMass S.P := (abs_nonneg _).trans hErrBound
  have size : (1 : ℝ) ≤ atomCount x + atomCount y := by exact_mod_cast (one_le_atomCount x).trans (Nat.le_add_right ..)
  rw [S.rel_eval_partner] at hBound
  calc _ ≤ _ := abs_sub_le _ (dimensionGain (x.eval b) (y.eval b) * relativeDimension (S.degreeBlockSubspace t)) _
    _ ≤ 5 * (atomCount x + atomCount y) * (C * S.P.ε * S.X.relativeMass S.P) + (atomCount x + atomCount y) * (C * S.P.ε * S.X.relativeMass S.P) :=
      add_le_add hBound (hErrBound.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end ArithmeticCore.E.UniformDimensionBounds
