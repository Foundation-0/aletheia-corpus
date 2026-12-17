/- Reading edition
Instantiates product embedding compatibility, the existence of monotone constants, and a
saturation property from imported inputs. It then derives the conditional consequence
assuming a uniform kernel level bound.
-/

import P.SpecialSubvarieties.T.TopLevelAssemblyInstances
import P.SpecialSubvarieties.P.ProductThetaEmbedding
import P.SpecialSubvarieties.F.FiniteBoundedRationalVectors
import P.SpecialSubvarieties.S.SecondaryBranchFullAssembly

set_option autoImplicit false
namespace ShimuraComponentBounds.J
open PureShimura2 MixedShimura3 MixedShimura3.ZilberPinkAssembly
theorem product_embedding_compat : ProductClosedTransfer := T.product_embedding_compat geometric_arithmetic_inputs lie_and_local_inputs (linear_input_of_heights ⟨⟩) (B.matrixBlock geometric_arithmetic_inputs lie_and_local_inputs (heights_statement ⟨⟩))
theorem monotone_constant_exists : UniformBoundsExist := HasBoundedDenominator.monotone_constant_exists geometric_arithmetic_inputs lie_and_local_inputs (heights_statement ⟨⟩) (height_consequence ⟨⟩) (lie_input_of_height_consequence ⟨⟩) (derived_linear_input ⟨⟩) (structural_identity ⟨⟩) (coefficient_input ⟨⟩) (denominator_input ⟨⟩) (denominator_companion ⟨⟩) (base_denominator_consequence ⟨⟩) PureShimuraBounds2.K.everyAtom.polynomial_matrix_degree_bounds
theorem hom_isSaturated : ComponentBoundsDescend := IsSaturated2.hom_isSaturated geometric_arithmetic_inputs (heights_statement ⟨⟩) lie_and_local_inputs.base (linear_input_of_heights ⟨⟩) (base_structure_input ⟨⟩) (derived_linear_input ⟨⟩) (coefficient_input ⟨⟩) (structural_identity ⟨⟩) (product_coefficient_result ⟨⟩) (projective_variety_input ⟨⟩) (structural_consequence ⟨⟩) (combined_lie_result ⟨⟩) (combined_structure_result ⟨⟩) (model_input ⟨⟩) (height_reduction_result ⟨⟩) (model_compatibility ⟨⟩)
theorem component_bounds_of_uniform_kernel_level : (∃ S, uniformKernelLevelBound S) → QualitativeComponentBoundsForm := uniform_of_explicit_tower_bounds product_embedding_compat hom_isSaturated monotone_constant_exists
end ShimuraComponentBounds.J
