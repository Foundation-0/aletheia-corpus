/- Reading edition
Assembles tower-bound estimates into the final statements, deriving small integer
solutions of rational linear systems and a height-gap alternative from special-point count
hypotheses at bounded levels.
-/

import P.SpecialSubvarieties.Z.ZilberPinkMainAssembly
import P.MixedShimura.T.ThetaGaloisAssembly
import P.MixedShimura.P.PlaceAndSpecialStatementAssembly
import P.MixedShimura.T.TopLevelAssemblyOfAuxiliaryInputs

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem linear_system_small_solution : MixedShimura2.SmallIntegerSolutionStatement := fun κ _ R a b => (MixedShimura2.ParabolicLieAlgebraBounds.integer_solution_bound_explicit κ R a b).imp fun _ x => ⟨GrowthBounds.up x.1, x.2⟩

theorem zilber_pink2 : MixedShimura2.Special2.ApproximableReductionStatement :=
  MixedShimura2.Special2.main_statement_of_auxiliary_inputs (special_group_orbit ⟨⟩) (atypical_estimates ⟨⟩) (local_uniformization2 ⟨⟩) (polynomial_perturbation_bounds2 ⟨⟩) (block_lie_products ⟨⟩) (lie_analytic_base ⟨⟩)
    (one_le_j ⟨⟩) (lambda_bounds_hold ⟨⟩) (analytic_uniformization_lie_base ⟨⟩) (uniformization_jacobian_cube ⟨⟩) (analytic_uniformization_assembled ⟨⟩) (analytic_uniformization_base3 ⟨⟩)
    (recursive_bound_spec_holds ⟨⟩) (analytic_uniformization_lie_consequence ⟨⟩) (analytic_uniformization_composite ⟨⟩) (clifford_sums_estimate ⟨⟩) (canonical_height_bound_for_induced_hom ⟨⟩) (uniformization_density_fact ⟨⟩)
    (isometry_congruent_identity_mod_four ⟨⟩) (unipotent_decomposition ⟨⟩) (special_main_consequence ⟨⟩) (MixedShimura2.PointedDifferentialAlgebra.exists_uniform_reduction_constant) (MixedShimura2.Special2.effective_siegel_of_explicit_bound linear_system_small_solution) (MixedShimura2.Special2.effective_normal_form_of_explicit_bound coordinateLieEstimate_holds)

theorem selectVectorBit (uniform_orbit_bound_holds : MixedShimura2.Special2.SegmentOutputsStatement) : MixedShimura2.Special2.ConjugatePlaceStatement ∧ MixedShimura2.Special2.MaximalThetaPlaceStatement ∧ MixedShimura2.Special2.SpecialUpToSmallSubStatement :=
  MixedShimura2.Special2.combine_classification_and_both_cases (optimal_assembled_bundle ⟨⟩) (optimal_lie_block_assembly ⟨⟩) (special_group_orbit ⟨⟩) (atypical_estimates ⟨⟩) (local_uniformization2 ⟨⟩) (polynomial_perturbation_bounds2 ⟨⟩)
    (energy_valuation_bounds2 ⟨⟩) (N.siegel_reduction_bounds) (analytic_uniformization_lie_base ⟨⟩) (recursive_bound_spec_holds ⟨⟩) (base_frame_input ⟨⟩) (global_sections ⟨⟩)
    (optimal_infinitesimal_action_minors ⟨⟩) (optimal_component_count ⟨⟩) (special_base_input ⟨⟩) (special_counting_input ⟨⟩) (special_finiteness ⟨⟩) (special_maximal_finiteness ⟨⟩)
    (special_final ⟨⟩) (special_descent_bounds ⟨⟩) (special_descent_count ⟨⟩) (special_descent_final ⟨⟩) (special_component_count ⟨⟩)
    (local_valuation_transfer_holds ⟨⟩) (valuation_domination_count ⟨⟩) (local_place_relation_holds ⟨⟩) (special_uniform_finiteness ⟨⟩) (rescale_unit ⟨⟩)
    (joint_index_input ⟨⟩) (joint_rescale_input ⟨⟩) (rounded_average ⟨⟩) (joint_rounding_input ⟨⟩) (atom_star ⟨⟩) (frobenius_relation_consequence ⟨⟩)
    (frobenius_atom_consequence ⟨⟩) (integral_conjugate ⟨⟩) (uniformHeightOrSubspace.heightBound_of_stabilizer uniformHeightOrSubspace.G.stabilizer_centralizer_inputs_hold) (GrowthBounds.specialization_with_monomial_proof) (GrowthBounds.transcendence_valuation_bound_proof) (uniformHeightOrSubspace.I.lattice_kernel_generators_bound
    (ZilberPinkAssembly3.frobenius_degree_input ⟨⟩) (atom_star ⟨⟩)) (uniformHeightOrSubspace.AnalyticRigidity.growth_main) (linear_system_small_solution) (coordinateLieEstimate_holds) (lieEquationEstimate_holds) (MixedShimura2.Special2.orbit_divisibility_bound_holds) (zilber_pink2) (uniform_orbit_bound_holds)

theorem height_gap_alternative_of_bounds (n : MixedShimura2.Special2.SegmentOutputsStatement) {j : ℕ} (hj : j ≤ 55)
    (cast_val_of_dvd : ∀ g M, logT 8 g M → ∀ r R, layeredSizeAtMost g r M R → MixedShimura2.Special2.LambdaSystemBound g r M (GrowthBounds.E j R)) :
    HeightGapAlternative :=
  MixedShimura2.PointedDifferentialAlgebra.level_bound_of_height_bound (mixed_arithmetic_ext ⟨⟩) (global_sections ⟨⟩) (special_base_input ⟨⟩) (special_level_finiteness ⟨⟩) (optimal_intersection_stability ⟨⟩) (selectVectorBit n).1
    (selectVectorBit n).2.1 (selectVectorBit n).2.2 (MixedShimura2.PointedDifferentialAlgebra.second_step_of_inputs (mixed_arithmetic_ext ⟨⟩) (weakly_special_lattice ⟨⟩) (optimal_intersection_stability ⟨⟩) (optimal_unlikely_intersection ⟨⟩)
    (global_sections ⟨⟩) (mixed_arithmetic_height_bound ⟨⟩) (mixed_arithmetic_discriminant ⟨⟩) (mixed_arithmetic_norm_bound ⟨⟩)) hj shearedGrading cast_val_of_dvd

end ZilberPink3.J
