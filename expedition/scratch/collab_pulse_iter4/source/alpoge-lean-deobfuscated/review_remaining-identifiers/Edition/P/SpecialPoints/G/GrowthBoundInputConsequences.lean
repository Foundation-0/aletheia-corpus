/- Reading edition
Derives the supplementary linear-algebra input and the jet-row reconstruction property
from Ackermann-type growth bounds on the scale function, using monotone iterate estimates
and nonvanishing of coordinate differences.
-/

import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations
import P.SpecialPoints.H.HeightBoundsForLinearAlgebra

set_option autoImplicit false
namespace PureShimuraBounds2.LatticeExpressionJoinBound
open PureShimuraBounds2.AlgebraicHeight
variable {F G : Sc}
theorem linear_systems_have_bounded_solutions (h : ∀ R, A 9 R ≤ F R) : BoundedLinearSystemSolutions F := fun _ _ _ _ _ _ _ => baseKernel.bounded_kernel_span_and_solutions h
theorem jet_row_reconstruction_of_inputs (h : DominatesIterates F G) : jetRowReconstruction G := fun R σ _ _ b c => ⟨fun _ _ p u s => IsIrreducibleClosed.mono ((monotone_A (by omega) R).trans (h.ack_le_iterate R)) (baseKernel.coords_height_of_countable_zero_set b c p u s),
  fun _ _ _ m x0 e => alg_bound_mono (baseKernel.norm_charpoly_root_le b c m x0 e) ((PureShimuraBounds2.K.aLeM h.1 (by omega) R).trans (h.iterate_le_dominating_scale R 5))⟩
end PureShimuraBounds2.LatticeExpressionJoinBound
