/- Reading edition
Duplicate edition of the tower excess development, defining excess and residue sums over
primes and bounding their nonnegative, dimension scaled, and log weighted totals by
quadratic radius terms.
-/

import P.NumberFields.S.SupportReductionComparisonStatements

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace TowerExcessBound

variable {A : LocalExpansionData} {k : ℕ}

open Classical in
def symmetricTowerExcess (E : A.B.IntegralSupportData k) (π : A.pairConsistencyIndicator) : ℝ :=
  if h : ∃ E' : LocalModels.Data2 (A.A₀.res π.1).M k, E.IsReduction π E' then
    ∑ j ∈ Finset.range (2 * E.totalRadius), (FiniteRankModel.relativeDimension (h.choose.sectionSpace (j + 1)) - FiniteRankModel.relativeDimension (E.sectionSpace (j + 1)))
  else 0

def localMapDefectTerm (E : A.B.IntegralSupportData k) (P : Nat.Primes) (j : ℕ) : ℝ :=
  (A.B.localMapDefect P (SupportReduction.graphEquationMatrix (SupportReduction.co E.mappedLift E.R (j + 1)))
    ((⊤ : A.M.Sub (Fin (j + 1))).blockSum (SupportReduction.lam E.z E.R))).toReal

def torsionSum (E : A.B.IntegralSupportData k) (P : Nat.Primes) : ℝ := ∑ j ∈ Finset.range (2 * E.totalRadius), localMapDefectTerm E P j

theorem tower_section_generated (E : A.B.IntegralSupportData k) (e : ℕ) : A.B.toEquivariantModel.Generated (E.sectionSpace e) :=
  (E.word_saturatedFamily_and_sections (fun v => (E.fin v).2) e e).2

theorem tower_excess_eq_sum (E : A.B.IntegralSupportData k) {π : A.pairConsistencyIndicator} (h : ∃ E' : LocalModels.Data2 (A.A₀.res π.1).M k, E.IsReduction π E') :
    symmetricTowerExcess E π = ∑ j ∈ Finset.range (2 * E.totalRadius), (FiniteRankModel.relativeDimension (h.choose.sectionSpace (j + 1)) - FiniteRankModel.relativeDimension (E.sectionSpace (j + 1))) := by
  rw [symmetricTowerExcess, dif_pos h]

theorem symmetricTowerExcess_nonneg (length : GenericFiberDegreeEstimates.SectionDimensionDefectBound) (E : A.B.IntegralSupportData k) (π : A.pairConsistencyIndicator) : 0 ≤ symmetricTowerExcess E π := by
  by_cases h : ∃ E' : LocalModels.Data2 (A.A₀.res π.1).M k, E.IsReduction π E'
  · rw [tower_excess_eq_sum E h]
    refine Finset.sum_nonneg fun j _ => sub_nonneg.2 ?_
    exact (length A E π.1 {π.2} (fun _ => h.choose) (j + 1) (by simpa using h.choose_spec)).1 π.2
      (Finset.mem_singleton_self _)
  · rw [symmetricTowerExcess, dif_neg h]

theorem residue_series_nonneg (E : A.B.IntegralSupportData k) (P : Nat.Primes) : 0 ≤ torsionSum E P :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem sum_tower_excess_le_dim_mul (length : GenericFiberDegreeEstimates.SectionDimensionDefectBound) (E : A.B.IntegralSupportData k) (P : Nat.Primes)
    (s : Finset (A.CoordPolynomial →+* ResidueClosureWittVectors P)) : ∑ τ ∈ s, symmetricTowerExcess E ⟨P, τ⟩ ≤ A.dim * torsionSum E P := by
  classical
  set t := s.filter fun τ => ∃ E' : LocalModels.Data2 (A.A₀.res P).M k, E.IsReduction ⟨P, τ⟩ E'
  have split : ∑ τ ∈ s, symmetricTowerExcess E ⟨P, τ⟩ = ∑ τ ∈ t, symmetricTowerExcess E ⟨P, τ⟩ := by
    refine (Finset.sum_filter_of_ne fun τ _ hNe => ?_).symm
    by_contra h
    exact hNe (by rw [symmetricTowerExcess, dif_neg h])
  rw [split]
  rcases t.eq_empty_or_nonempty with ht | ⟨τ₀, hMem92⟩
  · rw [ht, Finset.sum_empty]
    exact mul_nonneg (le_trans zero_le_one A.one_le_dim2) (residue_series_nonneg E P)
  have h₀ := (Finset.mem_filter.1 hMem92).2
  let E' : (A.CoordPolynomial →+* ResidueClosureWittVectors P) → LocalModels.Data2 (A.A₀.res P).M k := fun τ =>
    if h : ∃ E' : LocalModels.Data2 (A.A₀.res P).M k, E.IsReduction ⟨P, τ⟩ E' then h.choose else h₀.choose
  have red : ∀ τ ∈ t, E.IsReduction ⟨P, τ⟩ (E' τ) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    simp only [E', dif_pos h]
    exact h.choose_spec
  have hSumEq38 : ∀ τ ∈ t, symmetricTowerExcess E ⟨P, τ⟩ =
      ∑ j ∈ Finset.range (2 * E.totalRadius), (FiniteRankModel.relativeDimension ((E' τ).sectionSpace (j + 1)) - FiniteRankModel.relativeDimension (E.sectionSpace (j + 1))) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    rw [tower_excess_eq_sum E h]
    simp only [E', dif_pos h]
  rw [Finset.sum_congr rfl hSumEq38, Finset.sum_comm, torsionSum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (length A E P t E' (j + 1) red).2

theorem weighted_residue_sum_le (indicatorWeight : GenericFiberDegreeEstimates.SectionDegreeWithDefectsLowerBound) (E : A.B.IntegralSupportData k) (t : Finset Nat.Primes) :
    ∑ P ∈ t, torsionSum E P * Real.log (P : ℕ) ≤
      2 * E.totalRadius * (∑ v, A.D (E.z v) + 90 * E.totalRadius ^ 2 * Real.log (2 * E.H * E.totalRadius)) := by
  rcases Nat.eq_zero_or_pos E.totalRadius with h0 | hpos
  · simp [torsionSum, h0]
  have hSumEq38 : ∀ j ∈ Finset.range (2 * E.totalRadius), ∑ P ∈ t, Real.log (P : ℕ) * localMapDefectTerm E P j ≤
      ∑ v, A.D (E.z v) + 90 * E.totalRadius ^ 2 * Real.log (2 * E.H * E.totalRadius) := fun j hj => by
    have hj' : j + 1 ≤ 2 * E.totalRadius + 1 := by have := Finset.mem_range.1 hj; omega
    have low := indicatorWeight A E (j + 1) t hpos hj'
    have top := A.dg.nonpos _ (tower_section_generated E (j + 1))
    simp only [Finset.sum_neg_distrib] at low
    unfold localMapDefectTerm
    linarith
  calc ∑ P ∈ t, torsionSum E P * Real.log (P : ℕ)
      = ∑ j ∈ Finset.range (2 * E.totalRadius), ∑ P ∈ t, Real.log (P : ℕ) * localMapDefectTerm E P j := by
        simp only [torsionSum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ _j ∈ Finset.range (2 * E.totalRadius), (∑ v, A.D (E.z v) + 90 * E.totalRadius ^ 2 * Real.log (2 * E.H * E.totalRadius)) :=
        Finset.sum_le_sum hSumEq38
    _ = 2 * E.totalRadius * (∑ v, A.D (E.z v) + 90 * E.totalRadius ^ 2 * Real.log (2 * E.H * E.totalRadius)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem total_radius_eq_mul {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFiltration k R H N z) : C.E.totalRadius = k * R := by
  simp [Data2.totalRadius, C.range]

theorem reduction_adapted_of_units {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFiltration k R H N z) (π : A.pairConsistencyIndicator)
    (E' : LocalModels.Data2 (A.A₀.res π.1).M k) (hE : C.E.IsReduction π E') (s : A.CoordPolynomial)
    (unit : ∀ v, IsUnit (π.2 s - (N v : ResidueClosureWittVectors π.1))) : E'.IsAdapted (Pair.upper_companion π s, 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have hu := ((unit v).map (WittVector.constantCoeff (p := π.1))).ne_zero
  rw [map_sub, map_intCast] at hu
  simpa [Data2.formValue, hE.1 v, C.mappedLift v, ClassWordReduction.negativeShearMatrix, Pair.upper_companion, sub_eq_add_neg] using hu

end TowerExcessBound

open TowerExcessBound in
theorem tower_excess_bound_assembly (data : GenericFiberDegreeEstimates.LargePrimeReductionAndInjectivity) (length : GenericFiberDegreeEstimates.SectionDimensionDefectBound) (fiber : GenericFiberDegreeEstimates.GenericFiberReductionDistanceBound)
    (twice_score_sub_norm_sq_le : GenericFiberDegreeEstimates.PerfectFiltrationReducedFiberIdentity) (indicatorWeight : GenericFiberDegreeEstimates.SectionDegreeWithDefectsLowerBound) : TowerExcessBound := by
  intro A k R H N z C
  have rr : (C.E.totalRadius : ℝ) = k * R := by exact_mod_cast total_radius_eq_mul C
  refine ⟨symmetricTowerExcess C.E, torsionSum C.E, ⟨symmetricTowerExcess_nonneg length C.E, sum_tower_excess_le_dim_mul length C.E⟩,
    ⟨residue_series_nonneg C.E, fun t => ?_⟩, fun P s hP unit => ?_⟩
  · refine (weighted_residue_sum_le indicatorWeight C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.component2
    simp only [hz, C.H_eq_map_weight, rr, boxErrorTerm]
    have hkRNonneg : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  · obtain ⟨hex, inj⟩ := data A C P hP
    have off := reduction_adapted_of_units C P hex.choose hex.choose_spec s unit
    rw [twice_score_sub_norm_sq_le A C P hex.choose s hex.choose_spec inj off, tower_excess_eq_sum C.E hex, ← rr]
    exact fiber A C.E P hex.choose s hex.choose_spec off

end ArithmeticCore.NumberFields.BoxEstimates
