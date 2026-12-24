/- Reading edition
Bounds the Gram pairing of an independent partition element with a shifted frame value by
the cell dimension, assuming the coefficient table is supported on a single row.
-/

module

public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.Zeta.P.PrincipalUnitDiagonalReduction
public import P.Zeta.S.ScaledConeTelescoping
public import P.Zeta.G.GramOfPartitionElement
public import P.Zeta.I.IdentityRowUpdateFrames
public import P.Zeta.W.WeightedProfileDecreasing

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.SingleRowBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : WittMatrixFiltrationFamily W (m + 1)} {Z : Fin (r + 1) → SampleDomain → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem gram_partition_le_cellDim_single_row (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hc : IsTruncatedAntitone (m + 1) c) (hDataZ : Uniform2 fun ω α => Z α ω) (x : WittRing2 p) {k : ℕ} {Y : SampleDomain → Fin k}
    (hY : Indep (fun ω α => Z α ω) Y) {i : Fin (r + 1)} (hRowEq2 : ∀ l, l ≠ i → c l = 0) :
    pairing2 (partitionValue W (pair2 (fun ω α => Z α ω) Y)) (ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c)) ≤ hCellDim p (m + 1) (windowProfileFamily2 c U) := by
  classical
  obtain ⟨cp, hcp⟩ : ∃ cp : Fin (r + 1) → ℕ → ℝ≥0, ∀ l, cp l = c i := ⟨fun _ => c i, fun _ => rfl⟩
  obtain ⟨cm, hCmDef⟩ : ∃ cm : Fin (r + 1) → ℕ → ℝ≥0, ∀ l, cm l = if l = i then 0 else c i :=
    ⟨fun l => if l = i then 0 else c i, fun _ => rfl⟩
  have hCp2 : IsTruncatedAntitone (m + 1) cp :=
    ⟨fun l => by rw [hcp l]; exact hc.1 i, fun l j hj => by rw [hcp l]; exact hc.2 i j hj⟩
  have hCm : IsTruncatedAntitone (m + 1) cm := by
    refine ⟨fun l => ?_, fun l j hj => ?_⟩
    · rw [hCmDef l]
      split_ifs
      exacts [antitone_const, hc.1 i]
    · rw [hCmDef l]
      split_ifs
      exacts [rfl, hc.2 i j hj]
  have hShiftIncrementAdd : shiftIncrement (m + 1) cp = shiftIncrement (m + 1) c + shiftIncrement (m + 1) cm := by
    funext q
    obtain ⟨l, j⟩ := q
    simp only [shiftIncrement, Pi.add_apply, hcp, hCmDef]
    by_cases h : l = i
    · rw [h]; simp
    · simp [h, hRowEq2 l h]
  have hMatrixFrame : HasIndependentResidueRows (pascalShiftMatrix r x) :=
    ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors.PrincipalDiagonalBaseOfTeichmullerShears.is_frame_of_is_unit_det4 (by rw [det_binomial_matrix]; exact isUnit_one)
  have hIdentityFrame : HasIndependentResidueRows (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) :=
    ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors.PrincipalDiagonalBaseOfTeichmullerShears.is_frame_of_is_unit_det4 (by rw [det_one]; exact isUnit_one)
  have hDiagOne : pascalShiftMatrix r x i i = 1 := by simp [pascalShiftMatrix]
  obtain ⟨rowWitness, hw'⟩ := IdentityRowUpdate.frame_comb_update_row_identity S hξ hDataZ i (pascalShiftMatrix r x i) hDiagOne (shiftIncrement (m + 1) cp)
    (fun l j => by simp only [shiftIncrement, hcp])
  have hrows : ∀ w₁ w₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p), HasIndependentResidueRows w₁ → HasIndependentResidueRows w₂ →
      ∀ s : Finset (Fin (r + 1)), (∀ l ∈ s, w₁ l = w₂ l) → ∀ a : Fin (r + 1) × Fin (m + 1) → ℝ≥0,
        (∀ q : Fin (r + 1) × Fin (m + 1), q.1 ∉ s → a q = 0) → ξ Z w₁ a = ξ Z w₂ a := by
    intro w₁ w₂ h₁ h₂ s hs a ha
    have hoff : ∀ q : Fin (r + 1) × Fin (m + 1), q.1 ∉ Set.range (Function.Embedding.subtype (· ∈ s)) → a q = 0 :=
      fun q hq => ha q fun hs' => hq ⟨⟨q.1, hs'⟩, rfl⟩
    have e : w₁.submatrix (Function.Embedding.subtype (· ∈ s)) id = w₂.submatrix (Function.Embedding.subtype (· ∈ s)) id := by
      funext l k
      exact congrFun (hs l.1 l.2) k
    have e₁ : ξ Z w₁ a = ξ Z (w₁.submatrix (Function.Embedding.subtype (· ∈ s)) id) fun q => a ((q.1 : Fin (r + 1)), q.2) :=
      hξ.2.sub Z w₁ (Function.Embedding.subtype (· ∈ s)) a hDataZ h₁ hoff
    have e₂ : ξ Z w₂ a = ξ Z (w₂.submatrix (Function.Embedding.subtype (· ∈ s)) id) fun q => a ((q.1 : Fin (r + 1)), q.2) :=
      hξ.2.sub Z w₂ (Function.Embedding.subtype (· ∈ s)) a hDataZ h₂ hoff
    rw [e₁, e₂, e]
  have hUpdatedRowC : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)).updateRow i (pascalShiftMatrix r x i)) (shiftIncrement (m + 1) c) =
      ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c) :=
    hrows _ _ hw' hMatrixFrame {i} (fun l hl => by rw [Finset.mem_singleton.1 hl, updateRow_self]) _ fun q hq => by
      have h := hRowEq2 q.1 fun h' => hq (Finset.mem_singleton.2 h')
      simp [shiftIncrement, h]
  have hUpdatedRowCm : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)).updateRow i (pascalShiftMatrix r x i)) (shiftIncrement (m + 1) cm) =
      ξ Z 1 (shiftIncrement (m + 1) cm) :=
    hrows _ _ hw' hIdentityFrame (Finset.univ.erase i) (fun l hl => updateRow_ne (Finset.ne_of_mem_erase hl)) _ fun q hq => by
      have h : q.1 = i := by
        by_contra h'
        exact hq (Finset.mem_erase.2 ⟨h', Finset.mem_univ _⟩)
      simp [shiftIncrement, hCmDef, h]
  have hUpdatedRowShift : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)).updateRow i (pascalShiftMatrix r x i))
      (shiftIncrement (m + 1) c + shiftIncrement (m + 1) cm) =
      ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)).updateRow i (pascalShiftMatrix r x i)) (shiftIncrement (m + 1) c) ⊞₂
        ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)).updateRow i (pascalShiftMatrix r x i)) (shiftIncrement (m + 1) cm) :=
    hξ.2.add Z _ (shiftIncrement (m + 1) c) (shiftIncrement (m + 1) cm) hDataZ hw'
  have hbase : ∀ a : Fin (r + 1) × Fin (m + 1) → ℝ≥0, ξ Z 1 a = S.primePowerCombination (indicatorWeight U) (m + 1) Z a :=
    fun a => hξ.2.base Z a hDataZ
  have hXiSum : ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c) ⊞₂ ξ Z 1 (shiftIncrement (m + 1) cm) =
      ZeroEstimates.Cone.coneSum2 S (m + 1) (windowProfileFamily2 cp U) (fun ω α => Z α ω) := by
    rw [← hUpdatedRowC, ← hUpdatedRowCm, ← hUpdatedRowShift, ← hShiftIncrementAdd, rowWitness, hbase, cone_scaled_eq_lifting S hCp2 hU hUI hDataZ]
  have hXiIdentityCm : ξ Z 1 (shiftIncrement (m + 1) cm) = ZeroEstimates.Cone.coneSum2 S (m + 1) (windowProfileFamily2 cm U) (fun ω α => Z α ω) := by
    rw [hbase, cone_scaled_eq_lifting S hCm hU hUI hDataZ]
  have hmp := PartitionGramMass.gram_pair_partition_eq_sum_mass_of_indep S
    (fun l => ProfileDecreasing.weighted_profile_decreasing hCp2 hU hUI l) hDataZ hY
  have hmm := PartitionGramMass.gram_pair_partition_eq_sum_mass_of_indep S
    (fun l => ProfileDecreasing.weighted_profile_decreasing hCm hU hUI l) hDataZ hY
  have hPartitionXiSum := inner_box_left_of_compatible (partitionValue W (pair2 (fun ω α => Z α ω) Y)) (ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c)) (ξ Z 1 (shiftIncrement (m + 1) cm))
  rw [hXiSum, hmp, hXiIdentityCm, hmm] at hPartitionXiSum
  have hMassSumCp : ∑ l, ZeroEstimates.Cone.mass2 p (m + 1) (windowProfileFamily2 cp U l) =
      hCellDim p (m + 1) (windowProfileFamily2 c U) + ∑ l, ZeroEstimates.Cone.mass2 p (m + 1) (windowProfileFamily2 cm U l) := by
    unfold hCellDim
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : l = i
    · rw [h]
      have h0 : windowProfileFamily2 cm U i = fun _ _ => 0 := by
        funext j μ
        simp [windowProfileFamily2, hCmDef]
      have h1 : windowProfileFamily2 cp U i = windowProfileFamily2 c U i := by
        funext j μ
        simp [windowProfileFamily2, hcp]
      rw [h0, h1, ProfileDecreasing.mass_zero2, add_zero]
    · have h0 : windowProfileFamily2 c U l = fun _ _ => 0 := by
        funext j μ
        simp [windowProfileFamily2, hRowEq2 l h]
      have h1 : windowProfileFamily2 cp U l = windowProfileFamily2 cm U l := by
        funext j μ
        simp [windowProfileFamily2, hcp, hCmDef, h]
      rw [h0, h1, ProfileDecreasing.mass_zero2, zero_add]
  linarith

end ZetaTheory.ProjectiveLineShells.SingleRowBound
