/- Reading edition
Combines auxiliary inputs and sector data to establish the Ackermann level 14 component
bound under the additional adjoint action hypothesis.
-/

import P.SpecialSubvarieties.C.CoreInputInstantiations
import P.SpecialSubvarieties.T.TorsionReductionRigidityProof
import P.SpecialSubvarieties.C.CutOutFromAlgebraicInput
import P.SpecialPoints.T.ThetaAlgebraicityViaIntegrality

set_option autoImplicit false
namespace ShimuraComponentBounds.J
open PureShimura2 MixedShimura3 MixedShimura3.ZilberPinkAssembly
theorem sector_and_auxiliary_inputs : IsProductDecomp.TorsionReductionRigidity := IsProductDecomp.sector_and_auxiliary_inputs geometric_arithmetic_inputs lie_and_local_inputs (heights_statement ⟨⟩) (height_consequence ⟨⟩) (lie_input_of_height_consequence ⟨⟩) (IsProductDecomp.cut2 (PureShimuraBounds2.B.ThetaAlgebraicity2.slice_dimension_reduction PureShimuraBounds2.B.J.ratio_integrality_input))
theorem unconditional_statement : FaithfulActionComponentBoundsForm := component_bounds_of_torsion_reduction_rigidity sector_and_auxiliary_inputs
end ShimuraComponentBounds.J
