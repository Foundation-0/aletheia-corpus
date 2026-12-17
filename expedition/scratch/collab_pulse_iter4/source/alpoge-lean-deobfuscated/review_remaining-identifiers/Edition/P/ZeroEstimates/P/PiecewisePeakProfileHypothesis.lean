/- Reading edition
Defines a piecewise profile that rises linearly, saturates, then decays, and states the
hypothesis that such profiles satisfy the integral bound under growth and modulus
constraints.
-/

module
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions
public import P.ZeroEstimates.B.BranchConfigurationsAndEnergyInputs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def rampDefectProfile (k : ℕ) (lam : ℝ) (μ : ℝ) : ℝ := 2 * min 1 (μ * k / lam) - 1 - 2 * μ / lam

def ParameterizedProfileApproximation : Prop :=
  ∃ c : ℕ, ∀ (w : Setup2) (ω : PrimeWeights2) (S G L z lam : ℝ) (Y n B N k q : ℕ) [NeZero q],
    GrowthScale ω S G → ω.InDyadicRange Y (S ^ c)⁻¹ → 2 ≤ L → Real.log S ≤ L → Real.log G ≤ L → Real.log Y ≤ L →
    2 ≤ B → 2 * B + 5 ≤ n → (n : ℝ) ≤ Real.sqrt S → (N : ℝ) ≤ Real.sqrt S → S ^ c ≤ k → ((k : ℝ) * S) ^ c ≤ lam / k →
    lam ^ c ≤ Y → lam ^ 3 ≤ G → SizeParams ω S n (fun _ : Unit => q) → 1 ≤ z → Real.log q ≤ z → z ≤ Real.sqrt S →
    w.Has2 ω S n (fun (_ : Nat.Primes) (_ : Unit) => thresholdProfile (rampDefectProfile k lam) (1 / (2 * B)) N) (fun _ => q)
      (N * lam * z * L ^ c) (10 * N / S)

end ZeroEstimates
