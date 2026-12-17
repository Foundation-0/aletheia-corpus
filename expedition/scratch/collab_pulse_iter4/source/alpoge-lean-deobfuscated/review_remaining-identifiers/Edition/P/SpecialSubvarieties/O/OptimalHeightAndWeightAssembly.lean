/- Reading edition
Proves a height bound for optimal subvarieties and a weight bound statement, and assembles
block, generation and level lemmas into an Ackermann-type component bound.
-/

import P.SpecialSubvarieties.E.ExplicitBoundsFinalAssembly
import P.SpecialSubvarieties.S.SubvarietyEquationDegreeBounds
import P.SpecialSubvarieties.A.AckermannLevelBounds
import P.SpecialSubvarieties.B.BlockDiagonalSiegelEmbedding
import P.SpecialSubvarieties.D.DimensionUltraproductUpgrade
import P.SpecialSubvarieties.L.LieAlgebraSliceRestriction
import P.SpecialSubvarieties.P.PrimeToTorsionGenerationProof
import P.SpecialSubvarieties.E.EquationHeightBound
import P.SpecialSubvarieties.K.KeyVanishingConstruction
import P.SpecialSubvarieties.F.FiniteGrowthSpanAlgebra
import P.Siegel.L.LevelThetaQuarticRelation
import P.Siegel.L.LevelChangeLiftOfSubvarieties
import P.SpecialSubvarieties.P.ProductEquationBound
import P.SpecialSubvarieties.D.DescentVanishingHomogenization
import P.AdditionalResults.H.HomogenizedIterationBounds
import P.SpecialSubvarieties.C.CountingBoundBaseCase

set_option autoImplicit false
namespace GrowthBounds.ExplicitBoundsAndTwoVarietyInputs
open Siegel2 ZilberPinkAssembly3

theorem optimal_height_bound_proof : X.SubvarietyDegreeBound := X.subvariety_bound_from_combined smul_up_eq_self growth_at_twentieth_iterate GrowthBounds.importedMixedShimuraEffectiveBound

theorem weight_bound_assembly : ThetaSystemFromGrowthBounds :=
  have c := P.thetaDecomposition_holds J.profileMoment
  combined_hypotheses.weight_bound_assembly J.profileMoment combined_hypotheses.baseEstimate (combined_hypotheses.shiftDerivation J.profileMoment c combined_hypotheses.baseEstimate (P.quartic_relation_proof J.profileMoment c P.theta_quartic_addition_holds combined_hypotheses.baseEstimate)) (combined_hypotheses.stepEstimate2 J.profileMoment c combined_hypotheses.baseEstimate)

theorem importedPureShimuraEffectiveBound : AckermannComponentBoundsForm :=
  have b := U.BlockDiagonalCompat.matrixBlock (prelim_auxiliary_hypothesis ⟨⟩)
  have g := U.PrimeToPTorsionGeneration.gen_spec_of_exists smul_up_eq_self b
  have l := U.uniformGeneralTypeBound.of_dist_le2 smul_up_eq_self (core_frame_statement ⟨⟩) (theta_bound_above_imaginary_floor ⟨⟩) (theta_invariance_input ⟨⟩) (prelim_consequence ⟨⟩) U.AlgebraicRelationProperty.published_result
  U.top
    (U.KeyVanishingStatement.key_from_inputs_proof smul_up_eq_self (lie_domain_algebraicity2 ⟨⟩) b (U.DimensionUltraproduct.upper_bound_of_constraints (local_uniformization2 ⟨⟩) (subalgebra_gradient_models2 ⟨⟩) (energy_valuation_bounds2 ⟨⟩) (block_lie_products ⟨⟩) b)
      (U.SliceLieAlgebra.lowerBound_of_routing smul_up_eq_self (local_uniformization2 ⟨⟩) (lie_domain_algebraicity2 ⟨⟩) b) g
      (U.EquationHeightBound.equation_height_bound_of_inputs (primary_structure_derived ⟨⟩) (auxiliary_estimate_input ⟨⟩) (combined_primary_estimate ⟨⟩) (defining_matrix_height_bound5 ⟨⟩)))
    l (U.ProductEquationBound.product_equation_proof smul_up_eq_self b g U.FiniteGrowthAlgebra.inducedMap U.AlgebraicRelationProperty.published_result)
    (U.DescentVanishing.of_dist_le2 smul_up_eq_self (core_frame_statement ⟨⟩) (theta_bound_above_imaginary_floor ⟨⟩) (theta_invariance_input ⟨⟩) (prelim_consequence ⟨⟩) U.FiniteGrowthAlgebra.inducedMap U.AlgebraicRelationProperty.published_result l) (U.IterationCountBound.derive_level_vanishing_bound J.mem_admissible_iff smul_up_eq_self)
    (U.base_case_and_squaring_holds smul_up_eq_self J.mem_admissible_iff growth_at_twentieth_iterate explicit_projection_entry_bound weight_bound_assembly tower_bound_of_regular_zero_estimates combined_hypotheses.left_independent_input_proof (ThetaAndLieBounds.tower_bound_from_frame J.dyadic_theta_frame lie_congruence_divisibility)
      (combined_hypotheses.eqn (uniform_height_key_assembly ⟨⟩) combined_hypotheses.cut) J.htBound6 (ThetaAndLieBounds.explicit_bound_from_frame J.dyadic_theta_frame))

end GrowthBounds.ExplicitBoundsAndTwoVarietyInputs
