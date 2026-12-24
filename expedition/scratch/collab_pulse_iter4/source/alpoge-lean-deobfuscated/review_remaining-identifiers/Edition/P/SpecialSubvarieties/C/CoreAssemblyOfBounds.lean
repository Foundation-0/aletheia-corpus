/- Reading edition
Packages the core imported hypotheses into a single record, then derives uniform
coordinate bounds and an eventual explicit bound statement from that record.
-/

import P.SpecialSubvarieties.Z.ZilberPinkDependencyAssembly
import P.AdditionalResults.U.UniformBoundsFromExplicitTowers

set_option autoImplicit false
namespace GrowthBounds
open ZilberPinkAssembly3

theorem smul_up_eq_self : IsTrivialOn :=
  ⟨prelim_auxiliary_hypothesis ⟨⟩, polynomial_perturbation_bounds2 ⟨⟩, energy_valuation_bounds2 ⟨⟩, block_lie_products ⟨⟩, lie_domain_transport_by_iso ⟨⟩, base_lemma_input ⟨⟩,
   quadratic_projection_bound2 ⟨⟩, aux_index_holds ⟨⟩, atypical_assembly ⟨⟩, primary_structure_input ⟨⟩, primary_structure_derived ⟨⟩, auxiliary_estimate_input ⟨⟩,
   frame_product_expansion_norm_bounds ⟨⟩, combined_primary_estimate ⟨⟩, theta_height_parallelogram_bounds4 ⟨⟩, binary_polynomial_input ⟨⟩, dyadic_theta_dependence4 ⟨⟩, unramified_discriminant2 ⟨⟩,
   base_frame_input ⟨⟩, height_bridge_frame_statement ⟨⟩, defining_matrix_height_bound5 ⟨⟩, lie_algebraic_input ⟨⟩, defining_height_consequence ⟨⟩, shift_algebraic_input ⟨⟩,
   assembled_analytic_input ⟨⟩, galois_height_input ⟨⟩⟩
theorem uniform_coordinate_bounds_of_core : frameExistence2 := frameExistence2_of_isTrivialOn smul_up_eq_self
theorem uniform_coordinate_bounds : Uniform3 := uniform_of_explicit_tower_bounds smul_up_eq_self (preliminary_consequence_input ⟨⟩) (atypical_reduction ⟨⟩) (analytic_uniformization_holds ⟨⟩) (main_theorem9 ⟨⟩)

end GrowthBounds
