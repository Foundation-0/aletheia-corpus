/- Reading edition
Transfers existence of rectangle kernels from the general framework to the version indexed
by a growth function, assuming a supplied growth hypothesis.
-/

import P.SpecialPoints.A.AuxiliaryRectangleAndGradedStatements
import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.SpecialPoints.B.BoundedGradedLieDataConstruction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2.FinitenessStatement

theorem rectangle_kernel_transfer {F : ℕ → ℕ} (g : PureShimuraBounds2.MonotoneWithAckermannLowerBound F) (o : PureShimura2.matrixSubring2.RectangleKernelExistence) : PureShimuraBounds2.M.BoundedCompatibleGradedLieData (PureShimuraBounds2.hxPolar F) := fun D R s =>
  PureShimuraBounds2.FiniteGrowthAlgebra.exists_bounded_graded_lie_model o D s.1 s.2.1.1 ((g.iter_le_of_le_nine (R := R) (j := 1)).trans (g.hMax2 (R := R) 1))

end PureShimura2.matrixSubring2.FinitenessStatement
