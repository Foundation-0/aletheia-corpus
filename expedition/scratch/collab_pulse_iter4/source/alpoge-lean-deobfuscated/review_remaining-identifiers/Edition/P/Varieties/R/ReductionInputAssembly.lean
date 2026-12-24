/- Reading edition
Combines reduction, height comparison and finiteness at bounded height. For a positive first parameter, coefficient
control gives controlled approximation. Taking the second parameter to be zero gives the torsion result.
-/

import P.Varieties.S.SpecializationLiftAndClearing
import P.Varieties.D.DyadicVanishingPolynomialZero
import P.Varieties.I.InitialDataConstruction
import P.Varieties.G.GenericSpecializationFinitenessTransfer
import P.AdditionalResults.H.HomogeneousIdealIntegralSummand
import P.Varieties.P.PrimeIdealIntegralReduction
import P.AdditionalResults.P.PropernessFromAuxiliaryIndex
import P.Varieties.R.ResidueGeneratorsAndZeroLoci
import P.Varieties.C.CompleteIntersectionFromZeroLocus
import P.Varieties.R.ResidueSaturationLifting
import P.AdditionalResults.H.HomogeneousIdealWitnessConstruction
import P.Varieties.P.ProjectiveIdealReductionAssembly
import P.Varieties.P.PolynomialGroupActionParametrization
import P.Varieties.A.AlgebraicFiberOrbitFiniteness
import P.Varieties.V.ValuationCriterionCoefficientControl
import P.Varieties.P.PositiveWeightCoefficientControl
import P.Varieties.F.FormOrbitFinitenessAssembly
import P.AdditionalResults.F.FiniteMatrixSubstitutionStabilizer
import P.AdditionalResults.S.ScalarPowerNearIdentity
import P.Varieties.G.GaloisCocycleScalarity
import P.Varieties.C.CharZeroExtensionStep
import P.Varieties.M.ModelFinitenessAssembly
import P.Varieties.L.LocalDerivationEstimates
import P.Varieties.F.FrameCoefficientBounds
import P.Varieties.A.AlgebraicSpecializationHeightExtension
import P.Varieties.S.SpecializationHeightFiniteness
import P.Varieties.B.BaseImportedModelLaws
import P.Varieties.A.AlgebraicDegreeBoundProof
import P.Varieties.S.SimpleRootLogDerivativeProof
import P.Varieties.L.LinearPositionChoice
import P.Varieties.I.IntegralityOverLocalRingProof
import P.Varieties.R.ResidualJacobianConstruction
import P.Varieties.A.AssemblyOfToolkitStructures
import P.Varieties.R.ResidueLocalFrameConstruction
import P.Varieties.K.KernelLocalDataFromDirections
import P.Varieties.A.AdjoinElementHeightControl
import P.Varieties.T.TorsionFreeMainCorollaries
import P.Hypersurfaces.F.FinitelyGeneratedFieldInputs

open ArithmeticCore

namespace ProjectiveVarieties2.D

theorem reduction_inputs : ReductionInputs2 where
  combineInputs2 := local_specialization_of_heights
  baseCondition := polynomial_eq_zero_of_dyadic_vanishing
  initialData3 := initial_data_of_core
  deriveCondition := specialization_finiteness_of_inputs
  summand := homogeneous_summand_of_insertion
  content := prime_integral_reduction_of_inputs
  proper := proper_of_first_aux_index
  ofOrbitClosed := integral_generators_of_residue_lift
  homogeneousGenerators := complete_intersection_of_zero_locus
  ofSummand := saturation_eq_of_residue_saturation
  idealWitnesses := ideal_witnesses_of_homogeneous_gens
  assembleWitnesses := ideal_reduction_of_inputs
  fullBoxFactor := polynomial_action_of_density
  frameInput := fiber_orbit_finite_of_inputs
  uniformFrameStep := coefficient_control_of_inputs
  positivePairCriterion := coefficient_control_of_positive_weights
  linearReduction := orbit_finiteness_main
  finiteStabilizer2 := finite_matrix_substitution_stabilizer
  scalarRigidity := scalar_of_scalar_pow_near_one
  scalarReduction := galois_cocycle_scalar_of_congruent_root
  stabilizerReduction2 := char_zero_extension_step
  linear := finiteness_of_core_hypotheses

theorem core_hypotheses : CoreHypotheses :=
  have o := to_combined_input
  have e := E.arithmetic_toolkit_holds.addClosure
  ⟨o, local_frame_of_residue o, SmoothHypersurfaces2.field_property_of_finite_generation, W.base_model_laws_hold o e, W.residual_jacobian_of_inputs o e (W.base_model_laws_hold o e)
    (W.degree_bound_holds o e) (W.jacobianPrimitive_of_imports o e) (W.linear_position_holds o e (E.height_constants_input.conductorInput o E.arithmetic_toolkit_holds))
    (W.integrality_holds o e)⟩

theorem height_extension_bound : AlgebraicHeightComparison := specialization_height_bound_of_algebraic ImportedLogarithmicSpecialAck.algebraic_specialization_height_bound

theorem bounded_height_finiteness : BoundedHeightFiniteness3 := finite_bounded_height_of_specialization to_combined_input ImportedLogarithmicSpecialAck.exists_total_specialization ImportedLogarithmicSpecialAck.bounded_rational_function_finiteness

theorem base_supplement_proof : ∀ a b, 0 < a → coefficientControl a b → ProjectiveFiniteness.ControlledApproximation a b := weightedPerturbation_of_inputs core_hypotheses reduction_inputs height_extension_bound bounded_height_finiteness

end ProjectiveVarieties2.D

namespace ProjectiveVarieties2.ProjectiveFiniteness

theorem torsion_of_smooth_case : Torsion2 := fun a ha =>
  have z := SmoothHypersurfaces2.explicit_bounds_of_ingredients
  D.base_supplement_proof a 0 ha (D.reduction_inputs.uniformFrameStep D.core_hypotheses matrix_traced_height_zero2 (chart_cover_of_implications SmoothHypersurfaces2.algebraic_component_inputs (analytic_component_inputs.primaryReduction z.slopeOneCover
    (Hyperbolic2.hyperbolicity_proof_steps.paired_pointwise_condition z.pointwiseInput z.exists_local_sheets_of_covering)) equation_law_implications algebraic_component_inputs)
    (uniform_frame_exists SmoothHypersurfaces2.algebraic_component_inputs ProjectiveVarieties2.compactness_consequences.1 (SmoothHypersurfaces2.OperatorModel.schwarz_disk_bound_of_support_rules SmoothHypersurfaces2.OperatorModel.log_support_rules) ProjectiveVarieties2.compactness_consequences.2 equation_law_implications algebraic_component_inputs)
    (D.bounded_coefficients_of_frames to_combined_input ImportedLogarithmicSpecialAck.frames_of_log_jacobian_bounds B.adjoin_height_control
      (D.local_derivation_estimates_of_inputs to_combined_input z.compactness ImportedLogarithmicSpecialAck.local_normal_crossing_frame (valuation_containment_bound to_combined_input))) a ha)

end ProjectiveVarieties2.ProjectiveFiniteness
