/- Reading edition
For positive mesh η, converts a bounded integer-indexed function with restricted
exponential support to an admissible indicator profile. Its upper index is the ceiling of
log(1.8)/η.
-/

module

public import P.Zeta.I.IntegerGridProfiles
public import P.Zeta.S.ShiftedProfileStageDefinitions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.GridAssembly.AuxiliaryEstimates7

open ZetaTheory.MatrixExpBound

theorem within_bounds_of_height_support {f : ℤ → ℕ} {m : ℕ} {η : ℝ} (hη : 0 < η) (hf : ∀ k, f k ≤ m)
    (hw : ∀ k : ℤ, f k ≠ 0 → 0 ≤ k ∧ Real.exp ((k + 1) * η) ≤ 1.8) :
    (WeightSystem.indicatorBelow f).withinBounds m 0 (topScaleIndex η) := by
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hIndexCondition => ?_⟩
  · intro a b hab
    simp only [WeightSystem.indicatorBelow]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [WeightSystem.indicatorBelow]
    split_ifs <;> simp
  · simp only [WeightSystem.indicatorBelow]
    have := hf k
    split_ifs with h1
    · omega
    · rfl
  · have hfNeZero : f k ≠ 0 := by
      intro h0
      apply hIndexCondition
      simp [WeightSystem.indicatorBelow, h0]
    obtain ⟨hkReal, hRest⟩ := hw k hfNeZero
    refine ⟨hkReal, ?_⟩
    have hl : ((k : ℝ) + 1) * η ≤ Real.log 1.8 := by
      rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
      exact hRest
    have hq : (k : ℝ) + 1 ≤ Real.log 1.8 / η := by
      rw [le_div_iff₀ hη]; exact hl
    have hc : Real.log 1.8 / η ≤ (⌈Real.log 1.8 / η⌉ : ℝ) := Int.le_ceil _
    have : (k : ℝ) + 1 ≤ (⌈Real.log 1.8 / η⌉ : ℝ) := le_trans hq hc
    unfold topScaleIndex
    exact_mod_cast (show (k : ℝ) < (⌈Real.log 1.8 / η⌉ : ℝ) by linarith)

end ZetaTheory.DefectVanishesOn.GridAssembly.AuxiliaryEstimates7
