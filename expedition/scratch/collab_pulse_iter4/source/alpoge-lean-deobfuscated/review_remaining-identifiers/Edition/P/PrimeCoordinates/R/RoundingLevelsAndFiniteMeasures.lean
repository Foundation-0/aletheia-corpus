/- Reading edition
Proves countability of irregular rounding levels for finite measures and studies bounded
profiles for measures concentrated on the interval [1,p).
-/

module

public import P.PrimeCoordinates.B.BoundedProfileRealizations
import P.PrimeCoordinates.M.MeasureDeterminedByThresholdTests
import P.PrimeCoordinates.R.RegularRoundingLevelDerivatives
import P.PrimeCoordinates.C.ClosedRelationRepresentableDensity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime]
theorem measure_eq_of_const_profile_tests {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (e : ∀ l : ℝ≥0, 0 < l → (GaloisWeightFamily.const (p := p) l).roundingErrorIntegral m =
      (GaloisWeightFamily.const (p := p) l).roundingErrorIntegral m') : m = m' :=
  Closure2.measure_eq_of_const_profile_tests h h' e
theorem countable_irregular_rounding_levels (m : Measure ℝ) [IsFiniteMeasure m] : {l : ℝ≥0 | ¬IsRegularRoundingLevel p m l}.Countable :=
  Closure2.countable_irregular_rounding_levels m
theorem profile_estimate_at_regular_level (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {l : ℝ≥0} (hl : IsRegularRoundingLevel p m l) (γ : GaloisWeightFamily (p := p)) :
    Tendsto (fun ε : ℝ≥0 => (((GaloisWeightFamily.const l).add (γ.smul ε)).roundingErrorIntegral m +
      ((GaloisWeightFamily.const l).weightTruncatedSub (γ.smul ε)).roundingErrorIntegral m -
      2 * (GaloisWeightFamily.const (p := p) l).roundingErrorIntegral m) / ε) (𝓝[>] 0) (𝓝 0) :=
  Closure2.profile_estimate_at_regular_level m h hl γ
theorem profile_relation_of_additive_tests (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (R : GaloisWeightFamily (p := p) → GaloisWeightFamily (p := p) → Prop)
    (congr : ∀ γ γ' δ δ', (∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) → R γ γ' → R δ δ')
    (add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ'))
    (smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)) (neg : ∀ γ γ', R γ γ' → R γ' γ)
    (pos : ∀ γ γ', R γ γ' → R (γ.weightTruncatedSub γ') (.const 0))
    (lim : ∀ γ γ', (∀ ε > 0, ∃ δ δ', R δ δ' ∧
      ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε) → R γ γ')
    (one : R (.const 1) (.const 0))
    (star : ∀ l, 0 < l → R ((GaloisWeightFamily.const l).extendedProfile3.add (GaloisWeightFamily.const l).roundingDeficit) (.const 0))
    (γ γ') : R γ γ' :=
  lim γ γ' fun _ hε => Closure2.Closed2.exists_approx_energy ⟨add, smul, neg, pos, one, star⟩ h γ γ' hε
end AuxiliaryTheory.PrimeCoordinates
