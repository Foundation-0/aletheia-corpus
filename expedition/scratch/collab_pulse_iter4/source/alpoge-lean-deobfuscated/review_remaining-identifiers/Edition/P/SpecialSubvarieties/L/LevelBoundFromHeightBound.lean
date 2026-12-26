/- Reading edition
Instantiates the level bound statement from imported inputs, and shows that a uniform
scheme height bound implies the level bound statement for the iterated growth function.
-/

import P.SpecialSubvarieties.L.LevelBoundFromExplicitInputs
import P.Shimura.E.EffectiveDivisibilityAndFinitenessBounds
import P.PureShimura.S.SecondaryBranchReduction
import P.Shimura.S.SmallPointOrValuationBound
import P.PureShimura.I.InertBranchConstruction
import P.PureShimura.H.HeightBoundsForTowerSegments
import P.SpecialPoints.G.GaloisTraceDescentAssembly
import P.SpecialPoints.B.BoundedLevelThreeParameter
import P.SpecialPoints.R.ResidueFamilyBoundAssembly
import P.SpecialSubvarieties.T.TranscendenceSpecializationProofs
import P.MixedShimura.M.MixedShimuraInputAssembly

set_option autoImplicit false
namespace ShimuraComponentBounds.R
open PureShimura2 MixedShimura3 ZilberPinkAssembly2
theorem level_bound_statement : SpecialRowScheduleBound :=
  have rel := Siegel2.uniformHeightOrSubspace.I.lattice_kernel_generators_bound (frobenius_degree_input ⟨⟩) (atom_star ⟨⟩)
  have fr := PureShimuraBounds2.EffectiveResidueSeparation.linear_combination_not_torsion (key_consistent_height ⟨⟩) (frame_degree_height ⟨⟩)
  have hLocalInput := FinitenessEstimates.ExponentAssembly.assemble_secondary_finiteness_bounds lie_and_local_inputs.lv lie_and_local_inputs.overflow_le_bucket_capacity lie_and_local_inputs.energyBounds lie_and_local_inputs.minLie (number_field_sl2_input ⟨⟩)
    (Siegel2.uniformHeightOrSubspace.bounded_constant_of_reduction_inputs (additional_joint_input2 ⟨⟩) (sector_and_auxiliary_inputs2 ⟨⟩) (upper_companion3 ⟨⟩) (joint_final_input ⟨⟩)) (Siegel2.uniformHeightOrSubspace.separated_sets_step_bound Siegel2.uniformHeightOrSubspace.straight_path_chain_bound)
    (bool_indicator ⟨⟩) (sl2_column_consequence ⟨⟩) (PureShimuraBounds2.H.G.complex_rho_grade_one_blocks lie_and_local_inputs.ch lie_and_local_inputs.aut lie_and_local_inputs.lv lie_and_local_inputs.overflow_le_bucket_capacity lie_and_local_inputs.energyBounds lie_and_local_inputs.minLie (joint_gram_input ⟨⟩) Siegel2.uniformHeightOrSubspace.integer_lattice_cramer_bounds_holds)
  have lv := H.E.secondary_branch_of_components lie_and_local_inputs.chartBound_scale lie_and_local_inputs.ub (lie_analytic_dvd_input ⟨⟩) (number_field_cast_input ⟨⟩) (number_field_val_input ⟨⟩) (number_field_sl2_input ⟨⟩) (frobenius_degree_input ⟨⟩) (atom_filtration ⟨⟩)
    (box_aux_index_ext ⟨⟩) (binary_field ⟨⟩) rel (Siegel2.uniformHeightOrSubspace.pairedRowProduct.integral_poly_degree_exponent_bound (mul_s2_condition ⟨⟩) (atom_filtration ⟨⟩) (additional_joint_input_proof2 ⟨⟩)) (paired_row_sections ⟨⟩)
    (height_unit_base ⟨⟩) (coordinate_selection_height ⟨⟩) (height_unit_combined ⟨⟩) (ultralimit_filtration ⟨⟩) (joint_expansion_height ⟨⟩) (rescale_unit ⟨⟩) (joint_index_input ⟨⟩)
    (joint_rescale_input ⟨⟩) (rounded_average ⟨⟩) (joint_rounding_input ⟨⟩) hLocalInput
  MixedShimura3.R.C.combine_classification_and_both_cases geometric_arithmetic_inputs.wt (MixedShimura3.R.C.classification_of_local_bounds GrowthBounds.specialization_with_monomial_proof GrowthBounds.transcendence_valuation_bound_proof (atom_star ⟨⟩) rel (frobenius_relation_consequence ⟨⟩) (frobenius_atom_consequence ⟨⟩) (prime_ideal_input ⟨⟩)
      (shift_lemma_input ⟨⟩) (base_frame_input ⟨⟩) lie_and_local_inputs.overflow_le_bucket_capacity geometric_arithmetic_inputs.wt o.valuation_bound_of_height (EffectiveDivisibility.double_bracket_compatibility auxiliary_generator_inputs.m0 auxiliary_generator_inputs.k auxiliary_generator_inputs.self_correspondence_preserves_leaves) lv)
    (H.U.mappedPoly.secondary_branch_inert_case geometric_arithmetic_inputs.wt geometric_arithmetic_inputs.h0 PureShimuraBounds2.EffectiveResidueSeparation.CoordPolynomial.bounded_inertia_and_extension fr (shift_lemma_input ⟨⟩) (integral_conjugate ⟨⟩))
    (H.U.mappedPoly.secondary_branch_noninert_case geometric_arithmetic_inputs.wt geometric_arithmetic_inputs.h0 PureShimuraBounds2.EffectiveResidueSeparation.bounded_specialization_exists PureShimuraBounds2.EffectiveResidueSeparation.mono PureShimuraBounds2.EffectiveResidueSeparation.CoordPolynomial.bounded_inertia_and_extension fr
      (H.LocalExpansionGalois.BoundedDatumAssembly.etale_lifts_under_localization_holds (shift_lemma_input ⟨⟩) (frame_degree_height ⟨⟩) (pair_model_property ⟨⟩) (prime_ideal_bound ⟨⟩) (prime_ideal_n_side ⟨⟩)))
theorem level_bound_of_height_bound {F : ℕ → ℕ} (g : PureShimuraBounds2.MonotoneWithAckermannLowerBound F) {S : Scheme2} (h : ∀ D R, PureShimuraBounds2.isBoundedDatum D R → PureShimuraBounds2.H.Support2 S D (F R)) : HeightGapAlternative (PureShimuraBounds2.hxPolar F) S :=
  level_bound_of_inputs o.isActiveSlot PureShimuraBounds2.H.exists_bounded_level_three_parameter level_bound_statement g h
end ShimuraComponentBounds.R
