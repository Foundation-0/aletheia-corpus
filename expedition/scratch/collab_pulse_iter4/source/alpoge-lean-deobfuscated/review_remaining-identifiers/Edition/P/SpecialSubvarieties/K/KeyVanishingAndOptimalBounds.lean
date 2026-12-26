/- Reading edition
Establishes the key vanishing statement from imported inputs and combines it with the
combined hypotheses to obtain mixed and Jacobi optimal bounds.
-/

import P.SpecialSubvarieties.C.CombinedHypothesesFinalTheorems
import P.SpecialSubvarieties.M.MaskAssignmentFinalAssembly
import P.MixedShimura.K.KeyVanishingAssembly

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem change_support_weight_bound : MixedShimura2.periodMatrix3.KeyVanishingStatement :=
  MixedShimura2.periodMatrix3.keyVanishing (optimal_assembled_bundle ⟨⟩) (optimal_lie_block_assembly ⟨⟩) (optimal_theta_assembly ⟨⟩) (optimal_minor_assembly ⟨⟩) K.hRelation3 (ZilberPinkAssembly3.frobenius_degree_input ⟨⟩) GrowthBounds.smul_up_eq_self matrixBlock
    (MixedShimura2.periodMatrix3.coordinate_embedding_properties (optimal_lie_block_assembly ⟨⟩)) maskAssignment_comparison low

theorem mixed_and_jacobi_optimal_bounds : ComplexMixedOptimalBounds ∧ ComplexJacobiOptimalBounds := uniform_of_explicit_tower_bounds combined_hypotheses change_support_weight_bound

end ZilberPink3.J
