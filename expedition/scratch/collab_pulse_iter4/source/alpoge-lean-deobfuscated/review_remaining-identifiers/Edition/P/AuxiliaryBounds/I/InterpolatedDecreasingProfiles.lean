/- Reading edition
Proves an elementary quadratic error inequality, closure of bounded measurable functions
under squaring, and that interpolating between two interlaced decreasing profiles by a
bounded nonnegative step remains a decreasing profile.
-/

module
public import P.AuxiliaryBounds.C.ConeFiltrationFromWindowPartition
public import P.AuxiliaryBounds.B.BoundedFunctionsAndLogIntegration
public import P.AuxiliaryBounds.C.ConeLayeredDigitSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.fiberCardBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels ZeroEstimates.Cone

variable {p n : ℕ} {A C : ℕ → ℝ → ℝ≥0}

theorem sq_error_le_of_close {u τ t δ μ B P : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hScalarCondition : 0 ≤ t) (hTLeTau : t ≤ τ)
    (he : τ - t ≤ δ * μ) (hDeltaNonneg : 0 ≤ δ) (hδ1 : δ ≤ 1) (hμ : μ ≤ P) (hμ0 : 0 ≤ μ) (hTauLe20 : τ ≤ B) :
    (t - u * t - τ) ^ 2 + (u * t) ^ 2 ≤ 2 * u ^ 2 * τ ^ 2 + δ * (2 * P * B + P ^ 2) := by
  have he0 : 0 ≤ τ - t := by linarith
  have hut : u * t ≤ u * τ := mul_le_mul_of_nonneg_left hTLeTau hu
  have hUMulTNonneg : 0 ≤ u * t := mul_nonneg hu hScalarCondition
  have hTauNonneg : 0 ≤ τ := by linarith
  have h1 : (t - u * t - τ) ^ 2 ≤ ((τ - t) + u * τ) ^ 2 := by
    have e : (t - u * t - τ) ^ 2 = ((τ - t) + u * t) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (u * t) ^ 2 ≤ (u * τ) ^ 2 := pow_le_pow_left₀ hUMulTNonneg hut 2
  have hP0 : 0 ≤ P := by linarith
  have hTauSubTLeDeltaMulP : τ - t ≤ δ * P := he.trans (mul_le_mul_of_nonneg_left hμ hDeltaNonneg)
  have h3 : (τ - t) ^ 2 ≤ δ * P ^ 2 := by
    have h : (τ - t) ^ 2 ≤ (δ * P) ^ 2 := pow_le_pow_left₀ he0 hTauSubTLeDeltaMulP 2
    have h' : δ * δ ≤ δ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg P)]
  have huB : u * τ ≤ B := by nlinarith
  have h4 : (τ - t) * (u * τ) ≤ (δ * P) * B := mul_le_mul hTauSubTLeDeltaMulP huB (by positivity) (by positivity)
  nlinarith [h1, h2, h3, h4]

theorem isBoundedMeasurable_sq {f : ℝ → ℝ} (hf : LogIntegration.IsBoundedMeasurable f) : LogIntegration.IsBoundedMeasurable (fun μ => f μ ^ 2) := by
  obtain ⟨hm, B, hB⟩ := hf
  refine ⟨hm.pow_const 2, B ^ 2, fun μ => ?_⟩
  calc |f μ ^ 2| = |f μ| ^ 2 := abs_pow _ _
    _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hB μ) 2

theorem isDecreasingProfile_interpolate (hA : IsDecreasingProfile n A) (hC : IsDecreasingProfile n C)
    (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {t : ℕ → ℝ → ℝ≥0} (htm : ∀ m, Measurable (t m))
    (hTLe17 : ∀ m μ, t m μ ≤ A m μ - C m μ) (hSupport29 : ∀ m μ, μ ∉ admissibleInterval p → t m μ = 0) (hVanish29 : ∀ m, n ≤ m → t m = 0)
    {s : ℝ≥0} (hs : s ≤ 1) : IsDecreasingProfile n (fun m μ => C m μ + s * t m μ) := by
  obtain ⟨hCMeasurable, ⟨boundC, hBC⟩, hCSpec, hCAux⟩ := hC
  obtain ⟨-, ⟨boundA, hBA⟩, -, -⟩ := hA
  refine ⟨fun m => (hCMeasurable m).add (measurable_const.mul (htm m)), ⟨boundC + boundA, fun m μ => ?_⟩, fun m μ => ?_,
    fun m hm => ?_⟩
  · exact add_le_add (hBC m μ)
      ((mul_le_of_le_one_left zero_le hs).trans ((hTLe17 m μ).trans (tsub_le_self.trans (hBA m μ))))
  · by_cases hμ : μ ∈ admissibleInterval p
    · calc C (m + 1) μ + s * t (m + 1) μ ≤ C (m + 1) μ + t (m + 1) μ :=
            add_le_add le_rfl (mul_le_of_le_one_left zero_le hs)
        _ ≤ C (m + 1) μ + (A (m + 1) μ - C (m + 1) μ) := add_le_add le_rfl (hTLe17 _ _)
        _ = A (m + 1) μ := add_tsub_cancel_of_le (hAC (m + 1) μ hμ).1
        _ ≤ C m μ := (hAC m μ hμ).2
        _ ≤ C m μ + s * t m μ := le_self_add
    · simp only [hSupport29 _ _ hμ, mul_zero, add_zero]
      exact hCSpec m μ
  · funext μ
    simp [hCAux m hm, hVanish29 m hm]

theorem isDecreasingProfile_truncatedRamp {j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {b : ℝ≥0}
    (hb : ∀ μ, γ μ ≤ b) : IsDecreasingProfile n (prefixProfile j γ) := by
  refine ⟨fun i => ?_, ⟨b, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold prefixProfile
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold prefixProfile
    split_ifs
    · exact hb μ
    · simp
  · unfold prefixProfile
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · simp
    · simp
  · unfold prefixProfile
    simp [show ¬ i < j by omega]

theorem admissible_cut_out [Fact p.Prime] {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (i : ℕ) : isAdmissibleWeight p (ZeroEstimates.cut2 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator ZeroEstimates.Cone.measurableSet_admissibleWindow, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ admissibleInterval p
  · simp [ZeroEstimates.cut2, Set.indicator_of_mem hμ, hB i μ]
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]

end ZeroEstimates.fiberCardBounds
