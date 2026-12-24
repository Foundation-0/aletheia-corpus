/- Reading edition
Defines effective statements giving a prime between Y and Y^c not dividing a given
integer, and bounding the log discriminant of a number field by a degree power times
ramified-prime log sum.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.R.RamificationHeightStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.ThetaAndLieBounds (ComplexSubfield Support2 HasIntegralHeightBound)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ExistsSmallNondividingPrime : Prop := ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 0 R₀ ∧
  ∀ Y levelPowerOperator : ℕ, 2 ≤ Y → 0 < levelPowerOperator → levelPowerOperator ≤ 2 ^ Y → ∃ l : ℕ, l.Prime ∧ Y < l ∧ l ≤ Y ^ c ∧ ¬ l ∣ levelPowerOperator
def LogDiscriminantPrimeSumBound : Prop := ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 0 R₀ ∧
  ∀ (k : Type) [Field k] [NumberField k], Real.log |(NumberField.discr k : ℝ)| ≤
  (Module.finrank ℚ k : ℝ) ^ c * ∑ p ∈ (NumberField.discr k).natAbs.primeFactors, Real.log p

end Siegel2.uniformHeightOrSubspace
