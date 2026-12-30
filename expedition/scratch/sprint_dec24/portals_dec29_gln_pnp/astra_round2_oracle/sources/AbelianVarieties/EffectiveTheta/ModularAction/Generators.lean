import AbelianVarieties.EffectiveTheta.ModularAction.DeterminantLaw
import AbelianVarieties.EffectiveTheta.ModularAction.Linear
import AbelianVarieties.EffectiveTheta.ModularAction.FunctionalEquation

namespace ThetaBound

open AnalyticThetaSeries.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem Step.siegel (s : Step Ω W) (h : InSiegelHalfSpace₂ Ω) : InSiegelHalfSpace₂ W := by
  cases s with
  | translate S hS => exact siegel_translate h hS
  | rotate U hU => exact siegel_rotate h hU
  | invert i => exact siegel_partialInversion h i

theorem exists_norm_Th_translate (h : InSiegelHalfSpace₂ Ω) (S : Matrix ν ν ℤ) (hS : S.IsSymm) (c : V ν) :
    ∃ a, ‖ThetaSeriesValue (Ω + S.map (↑)) c‖ = ‖ThetaSeriesValue Ω a‖ := by
  obtain ⟨T, hT⟩ := exists_governs_translate hS
  obtain ⟨a, ha⟩ := (hT Ω h).exists_norm c
  exact ⟨a, by simp [ha]⟩

theorem exists_norm_Th_rotate (h : InSiegelHalfSpace₂ Ω) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) (c : V ν) :
    ∃ a, ‖ThetaSeriesValue ((U.map (↑))ᵀ * Ω * U.map (↑)) c‖ = ‖ThetaSeriesValue Ω a‖ := by
  obtain ⟨T, hT⟩ := exists_governs_rotate hU
  obtain ⟨a, ha⟩ := (hT Ω h).exists_norm c
  exact ⟨a, by simp [ha]⟩

theorem exists_norm_Th_invert (h : InSiegelHalfSpace₂ Ω) (i : ν) (c : V ν) :
    ∃ a, ‖ThetaSeriesValue (partialInversion i Ω) c‖ ^ 2 = ‖Ω i i‖ * ‖ThetaSeriesValue Ω a‖ ^ 2 := by
  obtain ⟨a, ha⟩ := (governs_invert h i).exists_norm c
  have h0 : Ω i i ≠ 0 := fun e => by simpa [e] using im_diag_pos h i
  have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖Ω i i‖ := by
    rw [← norm_pow, one_div, cpow_ofNat_inv_pow]
    simp
  refine ⟨a, ?_⟩
  rw [ha, mul_pow, norm_div, div_pow, h1, norm_one, one_pow, ← mul_assoc, mul_one_div_cancel (norm_ne_zero_iff.2 h0),
    one_mul]

end ThetaBound
