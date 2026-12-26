/- Reading edition
Assembles many previously proved component statements into one combined consequence, given
a uniform orbit bound and a polynomial cut statement.
-/

import P.SpecialSubvarieties.Z.ZilberPinkFinalAssemblyPart2
import P.MixedShimura.U.UniformHeightBoundAssembly

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem radius2 (n : MixedShimura2.Special2.SegmentOutputsStatement) (e : BoundedThetaChartEquations) : HeightGapAlternative := height_gap_alternative_of_bounds n (by norm_num)
  (MixedShimura2.UniformizationLift.uniform_bound_all_levels (lambda_bounds_hold ⟨⟩) (analytic_uniformization_lie_base ⟨⟩) (uniformization_jacobian_cube ⟨⟩) (lie_analytic_dvd_input ⟨⟩) (lie_analytic_extension ⟨⟩)
    (level_four_periodic_vectors_fixed2 ⟨⟩) (ZilberPinkAssembly3.frobenius_degree_input ⟨⟩) (box_aux_index_ext ⟨⟩) (atom_filtration ⟨⟩) (uniformHeightOrSubspace.I.lattice_kernel_generators_bound
    (ZilberPinkAssembly3.frobenius_degree_input ⟨⟩) (atom_star ⟨⟩)) (uniformHeightOrSubspace.pairedRowProduct.integral_poly_degree_exponent_bound (mul_s2_condition ⟨⟩) (atom_filtration ⟨⟩) (additional_joint_input_proof2 ⟨⟩))
    (paired_row_sections ⟨⟩) (two_le_shift ⟨⟩) (ThetaAndLieBounds.siegel_entry_bound_holds) (binary_field ⟨⟩) (galois_enclosure_with_lifts ⟨⟩) (MixedShimura2.SymmetricOrbitExtensions.toValueContext2 (optimal_assembled_bundle ⟨⟩)
    (optimal_lie_block_assembly ⟨⟩) (optimal_minor_assembly ⟨⟩)) (optimal_intersection_stability ⟨⟩) uniformThetaBounds_holds GrowthBounds.J.mem_admissible_iff e heightLieStatement_holds)

end ZilberPink3.J
