/- Reading edition
Packages two rational input lifts, renamings, and compatible prime-power approximations
into data defining a scaled filtration for each prime and branch.
-/

import P.PrimeCoordinates.I.IntegralNodeEvaluationEstimates
import P.PrimeCoordinates.R.RationalLiftAndBoxApproximationConditions
import P.Arithmetic.S.ScaleFilterAndPowerEstimates
import P.PrimeCoordinates.R.RationalBoxLawLiftConditions
import P.PrimeCoordinates.G.GenericFiberDegreeAndPrimeAvoidance
import P.PrimeCoordinates.R.RationalLiftsOfSplitLevelSteps

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
variable [ArithmeticCore.Scale3.logT]
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}
structure _root_.ArithmeticCore.Scale3.FinitePlace2 (d : DegreeTheory A) {s : Sc} (𝒮 : ArithmeticCore.Scale3.StructuralData A n C₀ s) (j k : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : SampleDomain → ℤ
  Y : SampleDomain → ℤ
  hLocX : Loc X
  hLoc18 : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  hRatOne : IsRat d y₁ ((ArithmeticCore.Scale3.tOfScale s) + 1) D₁
  hRatTwo : IsRat d y₂ ((ArithmeticCore.Scale3.tOfScale s) + 1) D₂
  hApproxFirst : ArithmeticCore.Scale3.GoodApprox 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.interpolated j α) X
  lift₂ : ArithmeticCore.Scale3.GoodApprox 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → RenamingGroup
  E₁ : ∀ p : PrimeInDyadicInterval C₀ s.J, SampleDomain → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : PrimeInDyadicInterval C₀ s.J, SampleDomain → ZMod ((p.1 : ℕ) ^ n)
  exists_uniform_multiplier_of_lifts : ∀ p, Uniform2 (pair2 (E₁ p) (E₂ p))
  hat : ∀ p v, PrimePowerApproximation s (linearCombo (E₁ p) (E₂ p) (negatedNodeIndex k v)) (rename2 (g v) X) ∧ PrimePowerApproximation s (E₂ p) (rename2 (g v) Y)
abbrev _root_.ArithmeticCore.Scale3.FinitePlace2.x {s : Sc} {𝒮 : ArithmeticCore.Scale3.StructuralData A n C₀ s} {j k α ε₁ ε₂ D₁ D₂}
    (U : ArithmeticCore.Scale3.FinitePlace2 d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : PrimeInDyadicInterval C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := shiftedStep (𝒮 p).T j α (linearCombo (U.E₁ p) (U.E₂ p) (negatedNodeIndex k v)) (U.E₂ p)
variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
end AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
