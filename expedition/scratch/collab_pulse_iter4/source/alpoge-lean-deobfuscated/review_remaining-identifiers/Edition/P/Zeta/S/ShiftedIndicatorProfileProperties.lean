/- Reading edition
Shows that shifted indicators are binary and supported in the prescribed window, and
establishes decreasing profile properties for individual indicators and their totals.
-/

module

public import P.Zeta.C.ControlledConeApproximationSetup
public import P.Zeta.L.LogGridStepProfiles

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZetaTheory.GridApproximation.RenamingEquivariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.GridApproximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IndicatorProfileBounds

theorem is_decreasing_profile_sum2 {n : ℕ} {σ : Type} (s : Finset σ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ i, IsDecreasingProfile n (a i)) :
    IsDecreasingProfile n (∑ i ∈ s, a i) := by
  have hSumApply : ∀ m μ, (∑ i ∈ s, a i) m μ = ∑ i ∈ s, a i m μ := fun m μ => by
    simp only [Finset.sum_apply]
  refine ⟨fun m => ?_, ?_, fun m μ => ?_, fun m hm => ?_⟩
  · have e : (∑ i ∈ s, a i) m = fun μ => ∑ i ∈ s, a i m μ := funext (hSumApply m)
    rw [e]
    exact Finset.measurable_sum _ fun i _ => (ha i).1 m
  · choose B hB using fun i => (ha i).2.1
    exact ⟨∑ i ∈ s, B i, fun m μ => by
      rw [hSumApply]
      exact Finset.sum_le_sum fun i _ => hB i m μ⟩
  · rw [hSumApply, hSumApply]
    exact Finset.sum_le_sum fun i _ => (ha i).2.2.1 m μ
  · funext μ
    rw [hSumApply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [(ha i).2.2.2 m hm, Pi.zero_apply]

theorem indicator_grid_within_bounds {g : ℤ → ℕ} {n : ℕ} {β₀ η : ℝ} (hη : 0 < η) (hle : ∀ τ, g τ ≤ n)
    (hsupp : ∀ τ, g τ ≠ 0 → 0 ≤ τ ∧ (τ + 1) * η ≤ β₀) : (WeightSystem.indicatorBelow g).withinBounds n 0 ⌈β₀ / η⌉ := by
  refine ⟨fun τ a b hab => ?_, fun j τ => ?_, fun j τ hj => ?_, fun j τ hNonzero => ?_⟩
  · simp only [WeightSystem.indicatorBelow]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [WeightSystem.indicatorBelow]
    split_ifs <;> first | exact le_rfl | exact zero_le_one
  · simp only [WeightSystem.indicatorBelow]
    exact if_neg (by have := hle τ; omega)
  · have hg : g τ ≠ 0 := by
      intro h0
      apply hNonzero
      simp only [WeightSystem.indicatorBelow, h0]
      exact if_neg (Nat.not_lt_zero _)
    obtain ⟨h0, h1⟩ := hsupp τ hg
    have h2 : ((τ : ℝ) + 1) ≤ β₀ / η := (le_div_iff₀ hη).2 h1
    have h3 : (((τ + 1 : ℤ)) : ℝ) ≤ ((⌈β₀ / η⌉ : ℤ) : ℝ) := by
      push_cast
      exact h2.trans (Int.le_ceil _)
    have h4 : τ + 1 ≤ ⌈β₀ / η⌉ := by exact_mod_cast h3
    exact ⟨h0, by omega⟩

end IndicatorProfileBounds

open IndicatorProfileBounds

theorem shifted_indicator_zero_or_one {N k M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    profile2 f h η β j μ = 0 ∨ profile2 f h η β j μ = 1 := by
  unfold profile2 WeightSystem.toBoundedStep WeightSystem.indicatorBelow
  split_ifs <;> simp

theorem mem_window_and_bounds_of_profile_ne_zero (hW : ZeroEstimates.StandardWindowConventions) {ω : PrimeWeights2} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : UnitIntervalModel ω n k f β₀ h η)
    {P : Nat.Primes} (hP : P ∈ ω.S) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) (hNonzero : profile2 f h η β j μ ≠ 0) :
    μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ) ∧ h ≤ μ ∧ μ ≤ 1.4 * h := by
  obtain ⟨hh, hη, -, -, hAdmissible22, hβ₀, h1, hFinalCondition⟩ := hw
  obtain ⟨-, hS⟩ := hAdmissible22 β.1
  have hμ : 0 < μ := by
    by_contra hμ
    apply hNonzero
    simp [profile2, WeightSystem.toBoundedStep, hμ]
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log (μ / h) / η := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ⌈x⌉ - 1 := ⟨_, rfl⟩
  have hj : j < f β.1 τ - (β.2.1 : ℕ) := by
    by_contra hj
    apply hNonzero
    simp only [profile2, WeightSystem.toBoundedStep, WeightSystem.indicatorBelow, if_pos hμ, ← hx, ← hτ]
    exact if_neg hj
  obtain ⟨h0, hle⟩ := hS τ (by omega)
  have hc : ((⌈x⌉ : ℤ) : ℝ) = (τ : ℝ) + 1 := by
    rw [hτ]
    push_cast
    ring
  have hxpos : 0 < x := Int.ceil_pos.1 (by omega)
  have hXEtaLeBetaZero : x * η ≤ β₀ :=
    calc x * η ≤ ((⌈x⌉ : ℤ) : ℝ) * η := mul_le_mul_of_nonneg_right (Int.le_ceil x) hη.le
      _ = ((τ : ℝ) + 1) * η := by rw [hc]
      _ ≤ β₀ := hle
  have hXEtaEqLogRatio : x * η = Real.log (μ / h) := by
    rw [hx]
    exact div_mul_cancel₀ _ hη.ne'
  have hq : 0 < μ / h := div_pos hμ hh
  have hLogRatioPos : 0 < Real.log (μ / h) := hXEtaEqLogRatio ▸ mul_pos hxpos hη
  have hgt : 1 < μ / h := by
    have e := Real.exp_lt_exp.2 hLogRatioPos
    rwa [Real.exp_zero, Real.exp_log hq] at e
  have hHLtMu : h < μ := (one_lt_div hh).1 hgt
  have hLogRatioUpper : Real.log (μ / h) ≤ Real.log 1.4 := by
    have e := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1.4 by norm_num)
    have e2 : (1 : ℝ) / 100 ≤ 1 - (1.4 : ℝ)⁻¹ := by norm_num
    linarith
  have hRatioUpper : μ / h ≤ 1.4 := (Real.log_le_log_iff hq (by norm_num)).1 hLogRatioUpper
  have hMuUpper : μ ≤ 1.4 * h := (div_le_iff₀ hh).1 hRatioUpper
  have hPAux := hFinalCondition P hP
  rw [hW.1]
  exact ⟨⟨by linarith, by linarith⟩, hHLtMu.le, hMuUpper⟩

theorem shifted_add_total_indicator_bound {ω : PrimeWeights2} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : UnitIntervalModel ω n k f β₀ h η) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    profile2 f h η β j μ + totalIndicatorProfile (n := k) f h η β.1 (j + 1) μ ≤ totalIndicatorProfile (n := k) f h η β.1 j μ := by
  obtain ⟨-, -, -, -, hAdmissible22, -⟩ := hw
  obtain ⟨hF, -⟩ := hAdmissible22 β.1
  have hβ := β.2.1.isLt
  by_cases hμ : 0 < μ
  · simp only [profile2, totalIndicatorProfile, Finset.sum_apply, WeightSystem.toBoundedStep, WeightSystem.indicatorBelow, hμ, ↓reduceIte]
    generalize ⌈Real.log (μ / h) / η⌉ - 1 = τ
    have hFTau := hF τ
    have split : ∀ x : Fin k, (if j < f β.1 τ - (x : ℕ) then (1 : ℝ≥0) else 0) =
        (if j + 1 < f β.1 τ - (x : ℕ) then 1 else 0) + (if f β.1 τ - (x : ℕ) = j + 1 then 1 else 0) := by
      intro x
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun x _ => split x, Finset.sum_add_distrib, add_comm]
    refine add_le_add le_rfl ?_
    split_ifs with hj
    · have hk : f β.1 τ - j - 1 < k := by omega
      have key : (1 : ℝ≥0) = (fun x : Fin k => if f β.1 τ - (x : ℕ) = j + 1 then (1 : ℝ≥0) else 0)
          ⟨f β.1 τ - j - 1, hk⟩ := by
        show (1 : ℝ≥0) = if f β.1 τ - (f β.1 τ - j - 1) = j + 1 then 1 else 0
        rw [if_pos (by omega)]
      exact le_trans (le_of_eq key) (Finset.single_le_sum
        (f := fun x : Fin k => if f β.1 τ - (x : ℕ) = j + 1 then (1 : ℝ≥0) else 0)
        (fun _ _ => zero_le) (Finset.mem_univ _))
    · exact zero_le
  · simp [profile2, totalIndicatorProfile, Finset.sum_apply, WeightSystem.toBoundedStep, hμ]

theorem shifted_indicator_decreasing {ω : PrimeWeights2} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hw : UnitIntervalModel ω n k f β₀ h η)
    (β : Fin N × Fin k × Fin M) : IsDecreasingProfile n (profile2 f h η β) := by
  obtain ⟨-, hη, -, hUpper13, hAdmissible22, -⟩ := hw
  obtain ⟨hF, hS⟩ := hAdmissible22 β.1
  exact WeightSystem.toBoundedStep_isBounded (indicator_grid_within_bounds hη (fun τ => by have := hF τ; omega)
    (fun τ hNonzero => hS τ (by omega))) h η

theorem total_indicator_decreasing {ω : PrimeWeights2} {n k N : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hw : UnitIntervalModel ω n k f β₀ h η)
    (t : Fin N) : IsDecreasingProfile n (totalIndicatorProfile (n := k) f h η t) := by
  obtain ⟨-, hη, -, hUpper13, hAdmissible22, -⟩ := hw
  obtain ⟨hF, hS⟩ := hAdmissible22 t
  exact is_decreasing_profile_sum2 _ _ fun k' => WeightSystem.toBoundedStep_isBounded (indicator_grid_within_bounds hη (fun τ => by have := hF τ; omega)
    (fun τ hNonzero => hS τ (by omega))) h η

end ZetaTheory.GridApproximation.RenamingEquivariance
