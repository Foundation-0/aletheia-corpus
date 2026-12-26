/- Reading edition
Extracts components from the combined period representation bound, giving the nonperiodic
case statement, the subspace bound component, and a diagonal restriction property for
simple data admitting period representations.
-/

import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations
import P.SpecialPoints.N.NormalizedThetaReductionStatements

set_option autoImplicit false
namespace PureShimuraBounds2.LatticeExpressionJoinBound
open PureShimura2 Matrix
variable {F : Sc}
theorem nonperiodic_case_of_period_bounds (h : PeriodRepresentationBounds F) : boundedEmbeddingWithoutPeriodRep F := h.1
theorem progression2 (h : BoundedSubspaceCount F) : BoundedWeightEigenbasis F := h.1
theorem restricts_diagonal_of_period_bounds (h : PeriodRepresentationBounds F) (D : Datum2) (R : ℕ) (s : isBoundedDatum D R) (m : W.isIrreducibleDatum D) (c : ∃ g m, Nonempty (HermitianTransfer.PeriodRepresentation D.L D.y₀ g m)) : ThetaCoordinateBounds.RestrictsWithDiagonal D (F R) :=
  h.2 D R s m c
end PureShimuraBounds2.LatticeExpressionJoinBound
