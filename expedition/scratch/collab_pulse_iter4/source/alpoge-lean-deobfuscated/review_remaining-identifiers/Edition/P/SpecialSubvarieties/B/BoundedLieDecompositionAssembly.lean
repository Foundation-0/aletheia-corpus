/- Reading edition
Proves the bounded Lie decomposition statement by applying an imported estimate to several
preliminary hypotheses and auxiliary inputs.
-/

import P.SpecialSubvarieties.Z.ZilberPinkMainAssembly
import P.MixedShimura.C.CentralizerReductionToZilberPink
import P.MixedShimura.U.UniformSiegelReductionConstant
import P.Siegel.H.HodgeTraceMinimizationAndRigidity

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem certificateBoxes : BoundedLieDecomposition :=
  MixedShimura2.ParabolicLieAlgebraBounds.zilber_pink_statement_holds (coeff_norm_holds ⟨⟩) (prelim_auxiliary_hypothesis ⟨⟩) (local_uniformization2 ⟨⟩) (polynomial_perturbation_bounds2 ⟨⟩) (prelim_scaling_input ⟨⟩) (prelim_reduction_hypothesis ⟨⟩) (ThetaAndLieBounds.T.zilber_pink_main
    (coeff_norm_holds ⟨⟩) (atypical_estimates ⟨⟩) (polynomial_perturbation_bounds2 ⟨⟩) (stabilizer_finiteness ⟨⟩) (subalgebra_gradient_models2 ⟨⟩) (galois_twist_scalars ⟨⟩) (energy_valuation_bounds2 ⟨⟩))
    (lie_block_algebra_statement ⟨⟩) (jacobi_group_lift ⟨⟩) (mixed_coordinate_statement ⟨⟩) (complex_structure_equivariance ⟨⟩) (mumford_tate_algebra ⟨⟩) (conjugation_transport ⟨⟩) (unipotent_decomposition ⟨⟩)
    (weakly_special_lattice ⟨⟩) (MixedShimura2.PointedDifferentialAlgebra.exists_uniform_reduction_constant) (uniformThetaBounds_holds) (MixedShimura2.C.bounded_model_existence_holds (optimal_assembled_bundle ⟨⟩) (optimal_lie_block_assembly ⟨⟩) (optimal_infinitesimal_action_minors ⟨⟩) (optimal_component_count ⟨⟩)
    (optimal_height_comparison ⟨⟩))

end ZilberPink3.J
