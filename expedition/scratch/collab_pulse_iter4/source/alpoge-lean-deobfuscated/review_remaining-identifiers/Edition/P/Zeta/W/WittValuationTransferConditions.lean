/- Reading edition
Defines shifted Witt coordinate weights and specifies the hypotheses and error changes for
adjacent exponent transfers and adjustments of the zeroth exponent.
-/

module
public import P.Zeta.A.AdjacentLevelMarkedSplitting

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.MatrixExpBound
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

def shiftedWeightSum (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (s : ℕ) : ℝ :=
  ∑ ℓ : Λ, (WeightSystem.indicatorBelow fun j => f ℓ j + s - m).wt η m 0 (topScaleIndex η)

def AdjacentTransferCondition (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (θ : ℝ≥0) (Hn J lo2 hiLevel lo U dBound radiusBound3 offsetBound2 epsilonBound stepCost radiusStep kStep epsilonStep uStep hDeltaMul2 uMargin : ℝ) : Prop :=
  ∀ (s : ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε Uc : ℝ), s < m → 1 ≤ e s →
    Hn * J * 2 ^ e s ≤ (2 : ℝ) ^ e (s + 1) → (∀ α ≤ m, lo2 ≤ e α ∧ (e α : ℝ) + 1 ≤ hiLevel) →
    1 / 2 + 2 * (θ : ℝ) ≤ A → A ≤ 1 → 0 ≤ D → D + h * shiftedWeightSum η m f (s + 1) * Real.log 2 + stepCost ≤ dBound →
    R + radiusStep ≤ radiusBound3 → 0 ≤ o → o + kStep ≤ offsetBound2 → 0 ≤ ε → ε ≤ epsilonBound → Uc ≤ U →
    hiLevel * Real.log 2 + uMargin ≤ Uc →
    ∀ st : ScaledStageExpansion w sc h η m f e A D R o ε,
      ∃ st' : ScaledStageExpansion w sc h η m f (shiftExponentUp e s) (A - 2 * θ)
          (D + A * h * (shiftedWeightSum η m f (s + 1) - shiftedWeightSum η m f s) * Real.log 2 + stepCost) (R + radiusStep) (o + kStep) (ε + epsilonStep),
        ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaleWeights2 A (shiftedWeightSystem m f))) st.y lo Uc δ →
          PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaleWeights2 (A - 2 * θ) (shiftedWeightSystem m f))) st'.y lo (Uc - uStep) (δ + hDeltaMul2)

def ZeroExponentResetCondition (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (lo2 hiLevel lo U dBound radiusBound3 offsetBound2 stepCost radiusStep kStep epsilonStep uStep hDeltaMul2 uMargin : ℝ) : Prop :=
  ∀ (e₀ : ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε Uc : ℝ), (∀ α ≤ m, lo2 ≤ e α ∧ (e α : ℝ) + 1 ≤ hiLevel) →
    lo2 ≤ e₀ ∧ (e₀ : ℝ) + 1 ≤ hiLevel → A ≤ 1 → 0 ≤ D → D + stepCost ≤ dBound → R + radiusStep ≤ radiusBound3 → 0 ≤ o → o + kStep ≤ offsetBound2 →
    Uc ≤ U → hiLevel * Real.log 2 + uMargin ≤ Uc →
    ∀ st : ScaledStageExpansion w sc h η m f e A D R o ε,
      ∃ st' : ScaledStageExpansion w sc h η m f (Function.update e 0 e₀) A (D + stepCost) (R + radiusStep) (o + kStep) (ε + epsilonStep),
        ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaleWeights2 A (shiftedWeightSystem m f))) st.y lo Uc δ →
          PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaleWeights2 A (shiftedWeightSystem m f))) st'.y lo (Uc - uStep) (δ + hDeltaMul2)

end ZetaTheory.MatrixExpBound
