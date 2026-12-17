/- Reading edition
Proves log of powers of two, moduli transport for expansions, nonnegativity of weights,
admissibility of scaled shifted weights, and common zeros at zero shift.
-/

module
public import P.Zeta.W.WittValuationTransferConditions
public import P.Zeta.D.DyadicRefinementAndDominanceTransfer
public import P.Zeta.W.WeightDependentModulusTransfer

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.MatrixExpBound.StageBasics
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

theorem log_two_pow_cast (x : ℕ) : Real.log ((2 ^ x : ℕ) : ℝ) = x * Real.log 2 := by
  push_cast
  exact Real.log_pow _ _

theorem congr_modulus_at {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → WeightSystem}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {D R o ε : ℝ} (hq : q = q')
    (s : HasLocalProductExpansion w sc h η P q D R o ε) (p : σ → ℕ → ℝ → ℝ≥0) :
    ∃ s' : HasLocalProductExpansion w sc h η P q' D R o ε, ∀ lo U δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc p s.y lo U δ → PrimePowerApproximation.UniformStackApproximation sc p s'.y lo U δ := by
  subst hq
  exact ⟨s, fun _ _ _ hA => hA⟩

theorem wt_nonneg (P : WeightSystem) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ P.wt η m k₀ k₁ := by
  unfold WeightSystem.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  rw [sub_nonneg, Real.exp_le_exp]
  nlinarith

theorem scaledShiftedWeight_withinBounds {η : ℝ} (hη : 0 < η) {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} {A : ℝ≥0} (hA : A ≤ 1)
    (hAdmissible22 : UnitIntervalModel η f) (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    (scaleWeights2 A (shiftedWeightSystem m f) α).withinBounds m 0 (topScaleIndex η) := by
  have hs : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
  unfold WeightSystem.withinBounds scaleWeights2 shiftedWeightSystem shiftedProfile3 WeightSystem.indicatorBelow
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hJEq
    dsimp only
    by_cases h1 : j' < f α.1 k + (α.2 : ℕ) - m
    · have h2 : j < f α.1 k + (α.2 : ℕ) - m := lt_of_le_of_lt hJEq h1
      simp [h1, h2]
    · simp [h1]
  · intro j k
    dsimp only
    split_ifs
    · simpa using hA
    · simp
  · intro j k hj
    dsimp only
    have hfBound3 := hf α.1 k
    have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
    simp [hn]
  · intro j k hIdx
    dsimp only at hIdx
    have hj : j < f α.1 k + (α.2 : ℕ) - m := by
      by_contra hc
      simp [hc] at hIdx
    have hFNe : f α.1 k ≠ 0 := by omega
    obtain ⟨hkReal, hExp⟩ := hAdmissible22 α.1 k hFNe
    refine ⟨hkReal, ?_⟩
    have hl := Real.log_le_log (Real.exp_pos _) hExp
    rw [Real.log_exp] at hl
    have hk : ((k : ℝ) + 1) ≤ Real.log 1.8 / η := by rw [le_div_iff₀ hη]; exact hl
    unfold topScaleIndex
    exact Int.lt_ceil.mpr (by linarith)

theorem isCommonZero_of_zero_shift {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hf : ∀ ℓ k, f ℓ k ≤ m) (A : ℝ≥0)
    (α : Λ × Fin (m + 1)) (h0 : (α.2 : ℕ) = 0) : IsZeroWeightAt (scaleWeights2 A (shiftedWeightSystem m f)) α := by
  intro j k
  have hfBound3 := hf α.1 k
  have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
  simp [scaleWeights2, shiftedWeightSystem, shiftedProfile3, WeightSystem.indicatorBelow, hn]

end ZetaTheory.MatrixExpBound.StageBasics
