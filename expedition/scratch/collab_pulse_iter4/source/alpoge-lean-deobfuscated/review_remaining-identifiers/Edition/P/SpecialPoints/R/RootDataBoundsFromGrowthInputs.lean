/- Reading edition
Specializes the root data estimates to paired growth functions and derives the root data
existence criterion using linear, reconstruction and torsion hypotheses.
-/

import P.SpecialPoints.S.SupplementaryBoundStatements
import P.SpecialPoints.B.BoundedLieRootData

set_option autoImplicit false
namespace PureShimuraBounds2.LatticeExpressionJoinBound.BoundedRootData
variable {F G : Sc}
theorem blockProjectionMatrix (h : DominatesIterates F G) (lin : BoundedLinearSystemSolutions F) (hSignSq : tripleNormLimit F) : frameCoordinateAndSubspaceBounds G := root_data_bounds_of_linear_estimates h.1 h.2 lin hSignSq
theorem fix_advice (aut : Siegel2.F.domainAutomorphismProperties) (h : DominatesIterates F G) (lin : BoundedLinearSystemSolutions F) (jet_row_reconstruction_of_inputs : jetRowReconstruction F) (tor : BoundedAbelianLieExtension F) : boundedFullFrameExists G :=
  root_data_of_eigenvalue_and_torsion aut h.1 h.2 lin (fun R n M l x b c => (jet_row_reconstruction_of_inputs R (Fin n) b ((Fintype.card_fin n).trans_le c)).2 M l x) tor
end PureShimuraBounds2.LatticeExpressionJoinBound.BoundedRootData
