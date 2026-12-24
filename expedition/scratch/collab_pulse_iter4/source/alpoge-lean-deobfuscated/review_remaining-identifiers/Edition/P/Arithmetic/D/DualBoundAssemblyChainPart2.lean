/- Reading edition
Combines the dual estimates and the imported projective level bound to bound
the theta height of an abelian variety. The final constant uses ack 23 (t + 5).
-/

import P.Arithmetic.E.ExplicitProjectiveLevelEstimatesPart2
import P.AbelianHeights.T.TermModelAlgebraicProof
import P.AbelianHeights.A.AlgebraicModelsOverNumberFields
import P.AbelianHeights.V.ValuationExtensionToCompositum
import P.AbelianHeights.T.TranscendenceDescentAlongCompositum
import P.AbelianHeights.M.ModelArchimedeanNormBaseChange
import P.AbelianHeights.M.ModelArchimedeanNormCompatibility
import P.AbelianHeights.P.ProductModelsFromFactorModels
import P.AbelianHeights.L.LocalFormNormEstimates
import P.AbelianHeights.C.CompositumFromIntegrallyClosedBase
import P.AbelianHeights.D.DualPairsAndCompositumRestriction
import P.AbelianHeights.F.FrameHeightBoundAssembly
import P.AbelianHeights.C.ComplexAutomorphismExtensionPart2
import P.AbelianHeights.P.PAdicValuationsOnAlgebraicClosure
import P.AbelianHeights.E.EverywhereRegularFormClosure
import P.AbelianHeights.I.IntegerDenominatorsAndValuationBounds
import P.AbelianHeights.F.FractionalIdealValuationCriteria
import P.AbelianHeights.N.NearPthPowerApproximation
import P.AbelianHeights.T.ThetaGaloisChainAssembly
import P.AbelianHeights.C.ChartIntegralityOfLocalFormNorm
import P.AbelianHeights.S.SeparatingEmbeddingsByValuation
import P.AbelianHeights.V.ValuationBoundedDifferentialFrames
import P.AbelianHeights.D.DiscreteValuationUnitFactorization
import P.AbelianHeights.A.AdditiveAutomorphismGaloisCorrespondence
import P.AbelianHeights.T.ThetaTranslationActions
import P.AbelianHeights.K.KaehlerTopFormCoordinates
import P.AbelianHeights.T.TopFormBaseChangeFunctoriality
import P.AbelianHeights.K.KaehlerDifferentialTransfer
import P.AbelianHeights.R.RegularModelTripleFormDescent
import P.AbelianHeights.G.GaussPropertyForFrames
import P.AbelianHeights.R.ResidueTranscendenceOfGaussValuations
import P.AbelianHeights.G.GaussValuationOnPolynomials
import P.AbelianHeights.G.GaussValuationDiscreteness
import P.AbelianHeights.G.GenericThetaSpecialisation
import P.AbelianHeights.D.DualLatticeLevelSubgroups
import P.AbelianHeights.T.ThetaStructureLawAssembly
import P.AbelianHeights.C.CompositumBaseChangeToFiniteFields
import P.AbelianHeights.V.ValuationLiftOfFormNorms
import P.AbelianHeights.Z.ZeroDimensionalModelsAndCurveExistence
import P.AbelianHeights.T.ThetaGeneratorAssembly
import P.AbelianHeights.R.RegularityUnderNumberFieldBaseChange
import P.AbelianHeights.L.LocalFormNormInvariance
import P.AbelianHeights.F.FractionalIdealOrderForTopForms
import P.AbelianHeights.V.ValuationComapAndSupremumBound
import P.AbelianHeights.M.MonicEquationEstimateAssembly
import P.AbelianHeights.T.ThetaNullHeightInvariance
import P.AbelianHeights.C.CompositumDifferentialRankAndHeightTransfer
import P.AbelianHeights.C.CompositumLocalNormBound
import P.AbelianHeights.T.ThetaGroupPairingDuality
import P.AbelianHeights.I.IntegralChartModelsOverNumberFields
import P.AbelianHeights.C.ChartLogarithmicDerivativeFrames
import P.AbelianHeights.F.FaithfulTranslationActionHeights
import P.AbelianHeights.C.CountabilityOfAbelianVarietyFields
import P.AbelianHeights.P.PolynomialSieveBoundsAssembly
import P.AbelianHeights.I.IndependenceOfProductCoordinates
import P.AbelianHeights.T.TorsionLatticeDescent
import P.AbelianHeights.F.FiniteDimensionalInverseClosure
import P.AbelianHeights.A.AutomorphismsOfLinearlyDisjointCompositum
import P.AbelianHeights.C.CompositumValuationFractions
import P.AbelianHeights.R.ResidueFieldPerfectnessOfReductionConstants
import P.AbelianHeights.S.SymplecticNormalizationOfLattices
import P.AbelianHeights.P.PairPeriodMapAndShearedLattices
import P.AbelianHeights.L.LocalFormNormLiftBound
import P.AbelianHeights.Z.ZeroDimensionalAndGoodReductionCases
import P.AbelianHeights.F.FrameApproximationAssembly
import P.AbelianHeights.F.FaltingsHeightBoundAssembly
import P.AbelianHeights.E.EmbeddingCompatibilityOfFormNorms
import P.AbelianHeights.V.ValuationsOnAlgebraicNumbers
import P.AbelianHeights.H.HomogeneousThetaScaling
import P.AbelianHeights.R.RegularityOfThetaModularForms
import P.AbelianHeights.T.ThetaTranslationAutomorphisms
import P.AbelianHeights.T.TorsionCompatibilityAcrossLevels
import P.AbelianHeights.T.ThetaRelationsDefinedOverNumberFields
import P.AbelianHeights.R.RationalPeriodPointsDenseInjective
import P.AbelianHeights.T.ThetaCharacteristicTransformations
import P.AbelianHeights.L.LabelSymmetryOnPeriodPoints
import P.AbelianHeights.T.TorsionKernelModelFromThetaValues
import P.AbelianHeights.A.AlgebraicRealValuationExtension
import P.AbelianHeights.P.PlacePropertiesFromBoxEstimates
import P.AbelianHeights.T.TorsionLatticeGaloisCompatibility
import P.AbelianHeights.R.RadicalExtensionValuationEstimates
import P.AbelianHeights.T.ThetaHeightToFaltingsReduction

namespace ArithmeticCore.Effective.DualAssembly
open ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.Neron2 ArithmeticCore.AbelianHeights2.Dual ArithmeticCore.Effective.TwoPoleHeights

theorem dual_foundation : Dual.TopFormCoordinates :=
  top_form_coords_spec
theorem dual_foundation_step : Dual.TopFormBaseChange :=
  top_form_base_change_spec dual_foundation
theorem dual_foundation_pair : Dual.DifferentialTransfer :=
  differential_transfer_holds dual_foundation dual_foundation_step
theorem dual_auxiliary : Dual.RealValuationExtension :=
  valuation_extension_spec
theorem dual_auxiliary_step : Dual.ValuationExtension9 :=
  compositum_valuation_extension dual_auxiliary
theorem dual_imported_fact : Dual.GaussValuationExtension :=
  gauss_extension_proof
theorem dual_core_input : Dual.ScaledPointProperties :=
  place_axioms_holds
theorem dual_gauss_valuation_place : Dual.GaussValuationPlace :=
  gauss_place_spec
theorem dual_smooth_point_factorization : Dual.SmoothPointUnitFactorization :=
  smooth_point_factorization_proof
theorem dual_core_degree_height : Dual.FrameCriteria :=
  frame_criteria_of_representation dual_foundation dual_core_input dual_gauss_valuation_place dual_smooth_point_factorization
theorem dual_core_upgrade : Dual.GaussValuationFrame :=
  gauss_property_of_frames dual_foundation dual_core_input
theorem dual_core_refinement : Dual.ResidueFieldReduction :=
  residue_reduction_statement_holds dual_foundation dual_core_input
theorem dual_auxiliary_core : Dual.EmbeddingSeparation :=
  embedding_separation_spec dual_auxiliary dual_core_input
theorem dual_core_package : Dual.sharpWitnessExists :=
  local_form_norm_holds dual_foundation dual_core_input dual_gauss_valuation_place dual_core_degree_height dual_core_upgrade dual_core_refinement dual_auxiliary_core
theorem dual_auxiliary_package : Dual.IntegralSpecialization :=
  frame_approximation_holds dual_foundation dual_auxiliary dual_imported_fact dual_core_input dual_gauss_valuation_place dual_smooth_point_factorization dual_core_degree_height
theorem dual_core_variant : Dual.WeightedSupportSystem :=
  near_pth_power_proof dual_core_input
theorem dual_differential_frame_exchange : Dual.DifferentialFrameExchange :=
  differential_frame_exchange_of_scaled_points dual_foundation dual_core_input
theorem dual_core_closure : Dual.FrameLifting :=
  dual_frame_lifting dual_foundation dual_core_input
theorem lift : Dual.Lift :=
  dual_main dual_foundation dual_foundation_step dual_auxiliary dual_core_input dual_smooth_point_factorization dual_core_degree_height dual_core_package dual_auxiliary_package dual_core_variant
    dual_differential_frame_exchange dual_core_closure
theorem dual_compositum_fractions : Dual.Compositum2 :=
  compositum_fraction_spec dual_auxiliary_step dual_imported_fact dual_gauss_valuation_place dual_smooth_point_factorization
theorem dual_lift_consequence : Dual.PrimeExtensionNormBound :=
  local_norm_lift_bound lift
theorem dual_lift_package : Dual.CompositumLocalNorm :=
  compositum_local_norm_bound dual_core_input dual_core_package lift dual_compositum_fractions
theorem dual_foundation_bound : Dual.GaussResidueTranscendence :=
  gauss_residue_spec dual_foundation
theorem dual_foundation_package : Dual.ProductNormSubmultiplicative :=
  valuation_sup_bound_of_inputs dual_foundation dual_foundation_pair dual_core_upgrade dual_core_package dual_foundation_bound
theorem dual_step_consequence : Dual.NormScalingInvariance :=
  localFormNorm_invariance dual_foundation_step
theorem dual_subgroup_properties : Dual.DualSubgroupProperties :=
  ThetaGroup.theta_group_duality_proof
theorem dual_galois_correspondence : Dual.GaloisCorrespondence :=
  galois_correspondence_holds
theorem dual_compositum_automorphisms : Dual.CompositumAutomorphisms :=
  compositum_automorphism_spec
theorem dual_count_cover : Dual.FieldDescentFromHeights :=
  field_descent_holds dual_galois_correspondence dual_compositum_automorphisms
theorem dual_cover_consequence : Dual.TranslationHeightComparison :=
  compositum_galois_step_holds dual_compositum_automorphisms
theorem dual_cover_package : Dual.DualPairCompositum :=
  dual_pair_assembly dual_compositum_automorphisms dual_count_cover dual_cover_consequence
theorem dual_assembly_input : Dual.RelativeIndexNormInequality :=
  theta_galois_chain_proof dual_step_consequence dual_lift_consequence dual_lift_package dual_subgroup_properties dual_galois_correspondence dual_cover_package
theorem dual_points_input : Dual.ModelNormCompat :=
  model_norm_compat_holds
theorem dual_points_foundation : Dual.ModelNormBaseChange :=
  model_norm_base_change dual_foundation dual_points_input
theorem dual_imported_points : Dual.ProductIndependence :=
  product_independence_spec
theorem dual_points_pair : Dual.ProductModel :=
  product_model_spec dual_points_input dual_imported_points
theorem dual_points_consequence : Dual.CompositumDescent :=
  compositum_descent_spec dual_points_input
theorem dual_foundation_triple : Dual.EverywhereRegularClosure :=
  everywhere_regular_closure dual_foundation dual_foundation_step dual_foundation_pair
theorem dual_auxiliary_reduction : Dual.AlgebraicValuationBasics :=
  algebraic_valuation_property dual_auxiliary
theorem dual_reduction_witness : Dual.BaseChangeCompositum :=
  BaseChangeCompositum.base_change_compositum_proof
theorem dual_reduction_package : Dual.ExistsAbovePlace :=
  chart_frame_proof dual_foundation dual_auxiliary_step dual_core_input dual_points_consequence dual_reduction_witness
theorem dual_points_reduction : Dual.ExistsBelowPlace :=
  exists_integral_chart_model dual_points_consequence dual_auxiliary_reduction dual_reduction_witness
theorem dual_reduction_bound : Dual.FormIdealOrderBound :=
  ideal_order_bound_spec dual_foundation dual_foundation_step dual_auxiliary_reduction dual_reduction_package
theorem dual_foundation_corollary : Dual.IntegralModelDescent :=
  integral_model_descent_holds dual_foundation
theorem dual_core_reduction : Dual.LocalChartIntegrality :=
  local_chart_integrality_spec dual_foundation dual_foundation_step dual_core_package dual_points_reduction
theorem dual_imported_bound : Dual.FractionalIdealPowerBound :=
  ideal_power_spec
theorem dual_reduction_combo : Dual.LocalPowerBound :=
  ideal_height_step_holds dual_auxiliary_reduction dual_foundation_corollary dual_core_reduction dual_imported_bound
theorem dual_reduction_assembly : Dual.HeightComparison3 :=
  frame_height_bounds dual_auxiliary_reduction dual_reduction_witness dual_points_input dual_points_consequence dual_reduction_bound dual_reduction_combo
theorem dual_points_reduction_bound : Dual.RegularBaseChange :=
  baseChange_regular_spec dual_foundation dual_foundation_step dual_points_input dual_auxiliary_reduction dual_reduction_witness
theorem dual_complex_aut_extension : Dual.ComplexAutExtension :=
  complex_aut_extension
theorem dual_theta_analytic_facts : Dual.ThetaAnalyticFacts :=
  theta_properties_hold
theorem dual_theta_label_functoriality : Dual.ThetaLabelFunctoriality :=
  torsion_compatibility_across_levels
theorem dual_generic_theta_point_exists : Dual.GenericThetaPointExists :=
  theta_scaling_spec dual_theta_analytic_facts
theorem generic2 : Dual.ForGenericSequence :=
  generic_sequence_criterion dual_theta_analytic_facts
theorem dual_joint_package : Dual.PlaceResidueProperties :=
  dual_theta_theorem dual_complex_aut_extension dual_theta_analytic_facts generic2
theorem dual_joint_upgrade : Dual.TranslationAutomorphisms :=
  galois_image_assembly2 dual_complex_aut_extension dual_theta_analytic_facts dual_theta_label_functoriality generic2 dual_joint_package
theorem dual_joint_imported : Dual.ThetaShiftCocycle :=
  theta_level_transformation2
theorem dual_joint_assembly : Dual.ThetaLevelStructureExists :=
  theta_level_structure_exists_proof dual_theta_analytic_facts generic2 dual_joint_package dual_joint_upgrade dual_joint_imported
theorem dual_joint_regular : Dual.ThetaStructureHasLaw :=
  theta_structure_has_law_proof dual_complex_aut_extension dual_theta_analytic_facts dual_theta_label_functoriality generic2 dual_joint_package
theorem dual_joint_refined : Dual.GeometricDivisibilityAndTorsion :=
  theta_generation_assembly dual_complex_aut_extension dual_theta_analytic_facts dual_theta_label_functoriality generic2 dual_joint_package
theorem dual_galois_lattice_correspondence : Dual.GaloisLatticeCorrespondence :=
  GaloisLatticeCorrespondence.theta_translation_spec dual_galois_correspondence dual_theta_analytic_facts dual_joint_package
theorem dual_pair_for_lattice : Dual.DualPairForLattice :=
  DualPairForLattice.dual_pair_for_lattice_of_analytic dual_theta_analytic_facts
theorem dual_field_of_definition : Dual.FieldOfDefinitionStatement :=
  dual_main_theorem
theorem dual_linearly_disjoint_over_qbar : Dual.LinearlyDisjointOverQbar :=
  compositum_of_integrally_closed_base
theorem dual_joint_full : Dual.AbelianFunctionFieldInFixedField :=
  torsion_galois_compat_holds dual_complex_aut_extension dual_theta_analytic_facts dual_theta_label_functoriality generic2 dual_joint_package dual_galois_lattice_correspondence dual_field_of_definition dual_linearly_disjoint_over_qbar
theorem dual_torsion_descent_compositum : Dual.CompositumStatement :=
  torsion_descent_holds dual_complex_aut_extension dual_theta_analytic_facts dual_theta_label_functoriality generic2 dual_joint_package dual_galois_lattice_correspondence
theorem dual_height_jump : Dual.NumberFieldModelExists :=
  theta_model_holds dual_theta_analytic_facts dual_linearly_disjoint_over_qbar
theorem dual_span_cover : Dual.ExistsFormAtDivisibleLevels :=
  theta_modular_forms_spec dual_foundation dual_foundation_step dual_points_input dual_points_consequence dual_auxiliary_reduction dual_height_jump regular_model_and_theta_form_properties.1 regular_model_and_theta_form_properties.2.1
    regular_model_and_theta_form_properties.2.2 counting_prerequisites.span counting_prerequisites.cover
theorem dual_points_triple : Dual.OptimalFormTransfer :=
  embedding_form_norm_compatibility dual_foundation dual_foundation_step dual_points_input dual_points_foundation dual_foundation_triple
theorem dual_reduction_extension : Dual.OptimalFormRegularModel :=
  regular_model_descent_holds dual_foundation dual_foundation_step dual_points_input dual_points_consequence dual_auxiliary_reduction dual_reduction_witness
theorem dual_final_assembly : Dual.UniformizationEighthPowerNormBounds :=
  monic_equation_estimates dual_foundation_package dual_subgroup_properties dual_galois_correspondence dual_assembly_input dual_points_foundation dual_imported_points dual_points_pair dual_foundation_triple dual_generic_theta_point_exists
    dual_joint_assembly dual_joint_regular dual_joint_refined dual_pair_for_lattice dual_joint_full dual_torsion_descent_compositum dual_span_cover dual_points_triple
theorem small : Dual.Small2 :=
  small_cases_hold

theorem theta_height_ack_bound : ThetaHeightBoundForAbelian importedProjectiveLevelBound (finalHeightConstant2 importedProjectiveLevelBound fun t => ack 23 (t + 5)) :=
  theta_to_height_holds dual_theta_analytic_facts period_lattice_symplectic_frame term_model_algebraic balanced_uniformization_exists additiveCorrection theta_null_height_bound_holds _ _ _
    (fun _ _ h => ack_mono_right 23 (Nat.add_le_add_right h 5)) theta_height_bound_auxiliary_level fun g n =>
      ⟨projectiveLevelBound_pos g n, (dvd_mul_right _ _).mul_right _, (dvd_mul_left _ _).mul_right _⟩

end ArithmeticCore.Effective.DualAssembly
