/- Reading edition
Defines when a statement admits a uniform bound F(R) on its witness constant for all data
satisfying the size and admissibility hypotheses at level R.
-/

import P.SpecialPoints.U.UniformConstantBoundHypotheses
import P.PureShimura.P.PrimeReductionStatementsAndAssembly

set_option autoImplicit false
namespace PureShimuraBounds2.UniformConstantBounds
open PureShimura2 Setup6
def hasUniformBoundBy (S : Scheme2) (F : ℕ → ℕ) : Prop := ∀ D U₀ R, ScaleAtLeast65536 R → ParameterBoundsSetup S D U₀ R → BoundedAuxiliaryConstants S D R → ∃ c ≤ F R, domainConstantCondition S D U₀ c
end PureShimuraBounds2.UniformConstantBounds
