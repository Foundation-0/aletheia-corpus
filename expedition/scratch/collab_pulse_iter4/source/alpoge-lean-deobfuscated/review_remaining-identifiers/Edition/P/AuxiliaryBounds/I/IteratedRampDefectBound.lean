/- Reading edition
Defines a quantitative property requiring a uniform exponent for iterated ramp defect
profiles under growth, vanishing lift, and size hypotheses.
-/

module
public import P.AuxiliaryBounds.V.VanishingLiftWitnessScales
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.R.RampDefectProfileHypothesis

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

def ParameterizedProfileApproximation (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : Setup2 L) (ω : PrimeWeights2) (β : L ≃ₐ[ℚ] L) (S G xVal2 z lam : ℝ) (Y n B N k q : ℕ) [NeZero q],
    w.GrowthScale ω S G → w.supportedSet ≤ xVal2 → w.HasVanishingLift ω Y (S ^ c)⁻¹ → 2 ≤ xVal2 → Real.log S ≤ xVal2 → Real.log G ≤ xVal2 →
    Real.log Y ≤ xVal2 → 2 ≤ B → 2 * B + 5 ≤ n → (n : ℝ) ≤ Real.sqrt S → (N : ℝ) ≤ Real.sqrt S → S ^ c ≤ k →
    ((k : ℝ) * S) ^ c ≤ lam / k → lam ^ c ≤ Y → lam ^ 3 ≤ G → w.SizeParams ω S n (fun _ : Unit => q) → 1 ≤ z →
    Real.log q ≤ z → z ≤ Real.sqrt S →
    w.Has2 ω S n (fun (_ : Nat.Primes) (_ : Unit) => ZeroEstimates.thresholdProfile (ZeroEstimates.rampDefectProfile k lam) (1 / (2 * B)) N) β
      (fun _ => q) (N * lam * z * xVal2 ^ c) (10 * N / S)

end ZeroEstimates.Field.Quantitative2
