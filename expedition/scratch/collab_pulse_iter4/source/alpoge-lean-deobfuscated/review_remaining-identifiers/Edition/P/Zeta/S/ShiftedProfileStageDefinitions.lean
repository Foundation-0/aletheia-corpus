/- Reading edition
Defines the top scale index, profile concentration conditions, shifted weight systems with
dyadic moduli, degree budgets, stage expansions, and the predicate that a stage expansion
dominates.
-/

module
public import P.Zeta.P.PairedResidueBoxTransformations
public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.S.SharedIntervalScaleEnvironment

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.MatrixExpBound
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

def topScaleIndex (η : ℝ) : ℤ := ⌈Real.log 1.8 / η⌉

def UnitIntervalModel (η : ℝ) {Λ : Type} (f : Λ → ℤ → ℕ) : Prop :=
  ∀ ℓ (k : ℤ), f ℓ k ≠ 0 → 0 ≤ k ∧ Real.exp ((k + 1) * η) ≤ 1.8

def isConcentratedProfile (c : ℝ) (n : ℕ) (η : ℝ) {Λ : Type} (f : Λ → ℤ → ℕ) : Prop :=
  (∀ ℓ (k : ℤ), 1.4 * (1 - 1 / 400) ≤ Real.exp (k * η) → Real.exp ((k + 1) * η) ≤ 1.4 * (1 + 1 / 400) →
      c * n ≤ f ℓ k) ∧
    ∀ ℓ (k : ℤ), f ℓ k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47

def shiftedProfile3 (m : ℕ) {Λ : Type} (f : Λ → ℤ → ℕ) (α : Λ × Fin (m + 1)) : ℤ → ℕ := fun k => f α.1 k + α.2 - m

def shiftedWeightSystem (m : ℕ) {Λ : Type} (f : Λ → ℤ → ℕ) (α : Λ × Fin (m + 1)) : WeightSystem := WeightSystem.indicatorBelow (shiftedProfile3 m f α)

def shiftedBoundedStep (h η : ℝ) (m : ℕ) {Λ : Type} (f : Λ → ℤ → ℕ) (α : Λ × Fin (m + 1)) : ℕ → ℝ → ℝ≥0 :=
  (shiftedWeightSystem m f α).toBoundedStep h η

def dyadicModulus (m : ℕ) {Λ : Type} (e : ℕ → ℕ) (α : Λ × Fin (m + 1)) : ℕ := 2 ^ e α.2

instance (m : ℕ) {Λ : Type} (e : ℕ → ℕ) (α : Λ × Fin (m + 1)) : NeZero (dyadicModulus m e α) :=
  ⟨pow_ne_zero _ two_ne_zero⟩

def stageDegreeBound2 (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (E : ℝ) : ℝ :=
  h * ∑ α : Λ × Fin (m + 1), WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * e α.2 * Real.log 2 +
    h * Fintype.card (Λ × Fin (m + 1)) * E

abbrev StageExpansion (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (E ρ o ε : ℝ) : Type :=
  HasLocalProductExpansion w sc h η (shiftedWeightSystem m f) (dyadicModulus m e) (stageDegreeBound2 h η m f e E)
    (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)))) o ε

abbrev ScaledStageExpansion (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε : ℝ) : Type :=
  HasLocalProductExpansion w sc h η (scaleWeights2 A (shiftedWeightSystem m f)) (dyadicModulus m e) D R o ε

def stageDominates (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (E ρ o ε lo U δ : ℝ) : Prop :=
  ∃ S : StageExpansion w sc h η m f e E ρ o ε, PrimePowerApproximation.UniformStackApproximation sc (shiftedBoundedStep h η m f) S.y lo U δ

end ZetaTheory.MatrixExpBound
