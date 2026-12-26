/- Reading edition
Proves existence of polynomial matrices with controlled coefficient size whose square
evaluates to a scalar diagonal, using a base construction and logarithmic determinant
defect estimates.
-/

import P.PureShimura.P.PolynomialMatrixSquareRoots
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.SpecialPoints.P.PolynomialHeightBoundsAndSquareRoots
import P.PureShimura.U.UniformAuxiliaryStatementsLevelFour
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.PolynomialMatrixSquareRoots
open Matrix Polynomial Finset
section
variable {R : Type} [CommRing R] (n : ℕ)
end
theorem polynomial_matrix_square_root_exists : PolynomialMatrixSquareRoot := fun m => by
  obtain ⟨c, l, r, l', h⟩ := PureShimuraBounds2.W.exists_polynomial_square_root_matrix m
  have := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.logDetDefect l
  have := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.logDetDefect l'
  exact ⟨c, r, h⟩
end PureShimura2.SubdataAndModularForms.PolynomialMatrixSquareRoots
