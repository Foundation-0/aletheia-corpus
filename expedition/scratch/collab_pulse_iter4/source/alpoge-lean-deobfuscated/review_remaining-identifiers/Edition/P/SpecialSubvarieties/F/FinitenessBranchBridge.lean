/- Reading edition
Assembles intermediate transport, Frobenius lifting, group decomposition, pair relation,
and subalgebra gradient hypotheses into the main finiteness branch packages by chaining
core reduction theorems and auxiliary estimates.
-/

import P.SpecialSubvarieties.A.AnalyticInputObligationDischarge
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.SpecialPoints.E.ExplicitInequalityBundle
import P.SpecialPoints.P.PowerOfTwoConstraintReduction
import P.SpecialPoints.A.AssemblyOfQuantitativeInputs
import P.PureShimura.G.GroupStepDerivation
import P.PureShimura.S.ShortTorsionElementProof
import P.PureShimura.T.TorusTagIndexProof
import P.PureShimura.W.WitnessFieldInputAssembly
import P.PureShimura.D.DenominatorBoundAssembly
import P.PureShimura.L.LocalGroupMembershipNearIdentity
import P.PureShimura.T.TransportGaugeAssembly
import P.PureShimura.P.PairRelationFrobeniusTwistAssembly
import P.PureShimura.C.CloseModelsExistenceAssembly
import P.PureShimura.D.DerivationCompatibilityProof
import P.PureShimura.F.FrobeniusLiftExistenceProof
import P.PureShimura.C.CountingAndOrbitFinalAssembly
import P.PureShimura.A.AlgebraicTorusConjugationOfCommutingFamilies
import P.PureShimura.T.TopLevelImplicationChain
import P.PureShimura.T.ThetaHeightBoundFromRigidity
import P.PureShimura.P.PigeonholeTranslateBounds
import P.PureShimura.A.AlgebraicNumbersInPadicCompletions
import P.PureShimura.L.LiftedHeightImageMembership
import P.PureShimura.B.BoundFromLowerBoundAndInvariance
import P.PureShimura.E.ExpansionDataFromGrowthProof
import P.PureShimura.L.LevelTransferAndMainAssembly
import P.PureShimura.G.GroupMembershipDescentAssembly
import P.PureShimura.C.ConjugacyFromAuxiliaryAssembly
import P.PureShimura.V.ValuationLowerTriangularizationProof
import P.PureShimura.I.IntegralDiagonalisingFrameAssembly
import P.PureShimura.S.SharedChannelParameterBounds
import P.PureShimura.A.AssemblyFromPositivityInputs
import P.PureShimura.H.HeightAssemblyFromTransport
import P.PureShimura.R.ReductionAssemblyFromTransport
import P.PureShimura.J.JordanTorusScalingExistence
import P.PureShimura.A.AuxiliaryPrimeCommutingProof
import P.PureShimura.S.SlotIndexConstruction
import P.PureShimura.L.LiftFiltrationPropertiesProof
import P.PureShimura.L.LiftDataAndTwoVariableFrobenius
import P.PureShimura.A.AlgebraicElementsInFiltrationProof
import P.PureShimura.F.FrobeniusEquationDescentProof
import P.PureShimura.R.RationalTorusFromCommutingProof
import P.PureShimura.E.ExpansionSeparabilityProofs
import P.PureShimura.S.StabilizerImplicationProof
import P.PureShimura.C.CompositePolynomialBoundsAndConjugators
import P.PureShimura.T.TorsionStabilizerFromHenselLifting
import P.PureShimura.V.ValuationTransferAndDecayProofs
import P.PureShimura.I.IsogenyTranslateImplicationProof
import P.PureShimura.M.MainStepAssemblyProof
import P.PureShimura.F.FormalCurveLiftProof
import P.PureShimura.N.NormBoundReductionProof
import P.PureShimura.F.FrameRigidityAssemblies
import P.PureShimura.E.EtaleUnitMinorLiftingProof
import P.PureShimura.P.PolynomialRootImplicationProof
import P.PureShimura.M.MainStepImplicationProof
import P.PureShimura.F.FrobeniusLiftImplicationProof
import P.PureShimura.R.RootExtractionImplicationProof
import P.PureShimura.G.GoodHashAndTransferAssembly
import P.PureShimura.I.IntermediateConsequenceChain
import P.PureShimura.B.BaseChangeInvarianceProof
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
namespace FinitenessBranchBridge
variable [PureShimuraBounds2.QuantitativeReduction.PointCountHypotheses]
theorem effective_chebotarev_frobenius (o : Hypotheses) : PureShimura2.E.EffectiveChebotarevFrobenius :=
  PureShimuraBounds2.QuantitativeReduction.PointCountHypotheses.ch
theorem forward_steps_main_implication (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.mainStepImplication :=
  PureShimura2.hasTranslationInvariantSize.main_step_implication_holds
theorem parallel_transport_unique (_o : Hypotheses) : PureShimura2.LatticeModel.ParallelTransportUnique :=
  PureShimura2.IsPrimrecBoundedIndex.parallelTransportUnique_holds
theorem transport_compatible_with_pullback (_o : Hypotheses) : PureShimura2.LatticeModel.TransportCompatibleWithPullback :=
  PureShimura2.IsPrimrecBoundedIndex.transportPullback_holds
theorem gauge_normal_form_unique (_o : Hypotheses) : PureShimura2.LatticeModel.GaugeNormalFormUnique :=
  PureShimura2.IsPrimrecBoundedIndex.gaugeNormalFormUnique_holds
theorem lift_admissible_and_unique (o : Hypotheses) : PureShimura2.LatticeModel.LiftAdmissibleAndUnique :=
  PureShimura2.LatticeModel.Witness.transport_package_of_inputs (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o)
theorem frobenius_structure_unique (_o : Hypotheses) : PureShimura2.LatticeModel.FrobeniusStructureUnique :=
  PureShimura2.IsPrimrecBoundedIndex.frobeniusStructureUnique_holds
theorem lang_lemma_statement (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.langLemmaStatement :=
  PureShimuraBounds2.QuantitativeReduction.estimates_of_bounded_fibers (bridge_level_estimate ‹_›) (PureShimuraBounds2.FiniteGrowthAlgebra.of_groundRelation PureShimuraBounds2.QuantitativeReduction.ack_nine_ground).lang
theorem chevalley_relations_statement (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.chevalleyRelationsStatement :=
  PureShimuraBounds2.QuantitativeReduction.estimates_of_bounded_fibers (bridge_level_bound ‹_›) (PureShimuraBounds2.FiniteGrowthAlgebra.of_groundRelation PureShimuraBounds2.QuantitativeReduction.ack_nine_ground).rel
theorem automorphism_decomp_statement (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.automorphismDecompStatement :=
  PureShimuraBounds2.QuantitativeReduction.estimates_of_bounded_fibers (bridge_level_consequence ‹_›) (PureShimuraBounds2.FiniteGrowthAlgebra.of_groundRelation PureShimuraBounds2.QuantitativeReduction.ack_nine_ground).aut
theorem environment_exists_for_place (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.LatticeModel.EnvironmentExistsForPlace S :=
  PureShimuraBounds2.QuantitativeReduction.PointCountHypotheses.env S
theorem arithmetic_forward_steps_exist (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.hasTranslationInvariantSize.ArithmeticForwardStepsExist S :=
  forward_steps_main_implication o (aux_final_consequence o) (bridge_orbit_input o) (bridge_orbit_aux_input o) (bridge_orbit_setup o) (bridge_fiber_step_input o) S (environment_exists_for_place o S)
theorem core_yields_uniform_generators2 (_o : Hypotheses) : PureShimura2.LatticeModel.CoreYieldsUniformGenerators :=
  PureShimura2.LatticeModel.core_yields_uniform_generators
theorem rational_frobenius_lift_implication (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.frobeniusLiftImplication :=
  PureShimura2.hasTranslationInvariantSize.frobenius_lift_implication_holds
theorem rational_frobenius_lift_exists (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.LatticeModel.RationalFrobeniusLiftExists S :=
  rational_frobenius_lift_implication o (aux_generator_base_input o) (valuation_matrix_bounds3 o) (aux_final_consequence o) (bridge_orbit_input o) (bridge_orbit_aux_input o) (bridge_orbit_step_input o) (bridge_orbit_setup o) (bridge_framework_refined o) S (arithmetic_forward_steps_exist o S)
theorem root_extraction_implication (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.rootExtractionImplication :=
  PureShimura2.hasTranslationInvariantSize.root_extraction_implication_holds2
theorem root_extraction_orbit_implication (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.polynomialRootImplication :=
  PureShimura2.hasTranslationInvariantSize.TorsionExponents.polynomial_root_implication_holds
theorem root_extraction_orbit_input (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.polynomialRootOfLocalRoots :=
  root_extraction_orbit_implication o (bridge_orbit_premise o) (bridge_framework_setup o) (bridge_assembly_aux_input o)
theorem root_extraction_aux_hypothesis (_o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.padicMatrixTorsionExponent :=
  PureShimura2.hasTranslationInvariantSize.TorsionExponents.padic_matrix_torsion_exponent_holds
theorem compatible_root_extraction (o : Hypotheses) : PureShimura2.LatticeModel.CompatibleRootExtraction :=
  root_extraction_implication o (bridge_orbit_aux_input o) (root_extraction_orbit_input o) (root_extraction_aux_hypothesis o)
theorem frobenius_deformation_unique (o : Hypotheses) : PureShimura2.LatticeModel.FrobeniusDeformationUnique :=
  PureShimura2.LatticeModel.TriBits.leveled_power_series_extension (parallel_transport_unique o) (frobenius_structure_unique o) (gauge_normal_form_unique o) (bridge_assembly_bound o)
theorem derivation_compatibility (o : Hypotheses) : PureShimura2.LatticeModel.DerivationCompatibility2 :=
  PureShimura2.LatticeModel.AuxiliaryHypothesis.derivation_compatibility_of_frobenius (frobenius_structure_unique o)
theorem frobenius_pair_iteration_properties (o : Hypotheses) : PureShimura2.LatticeModel.FrobeniusPairIterationProperties :=
  PureShimura2.LatticeModel.TriBits.leveled_pair_projection_bound (bridge_assembly_bound o)
theorem lift_data_exists (o : Hypotheses) : PureShimura2.LatticeModel.LiftDataExists :=
  PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts.lift_data_exists_of_bounds (bridge_assembly_bound o) (lattice_model_aux o) (bridge_orbit_derived o)
theorem lift_filtration_properties (o : Hypotheses) : PureShimura2.LatticeModel.LiftFiltrationProperties :=
  PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts.lift_filtration_properties_of_bounds (bridge_assembly_bound o) (bridge_orbit_derived o)
theorem algebraic_elements_in_filtration (o : Hypotheses) : PureShimura2.LatticeModel.AlgebraicElementsInFiltration :=
  PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts.algebraic_elements_in_filtration2 (bridge_orbit_derived o)
theorem frobenius_equation_descent (o : Hypotheses) : PureShimura2.LatticeModel.FrobeniusEquationDescent :=
  PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts.frobenius_equation_descent_of_bounds (bridge_assembly_bound o) (bridge_orbit_derived o)
theorem graded_family_lift_exists (o : Hypotheses) : PureShimura2.LatticeModel.GradedFamilyLiftExists :=
  PureShimura2.LatticeModel.TriBits.main_assembly_of_inputs2 (parallel_transport_unique o) (frobenius_structure_unique o) (gauge_normal_form_unique o) (bridge_assembly_bound o) (lift_filtration_properties o) (algebraic_elements_in_filtration o) (frobenius_equation_descent o)
theorem effective_torus_from_unipotents (_o : Hypotheses) : PureShimura2.LatticeModel.EffectiveTorusFromUnipotents :=
  PureShimura2.LatticeModel.UnipotentWeightBounds.jordan_torus_scaling
theorem effective_automorphism_finite_index (o : Hypotheses) : PureShimura2.LatticeModel.EffectiveAutomorphismFiniteIndex :=
  PureShimuraBounds2.QuantitativeReduction.QuantitativeInputReductions.hkLe3 (lattice_model_comparison ‹_›)
theorem iwasawa_decomp_statement (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.iwasawaDecompStatement :=
  PureShimuraBounds2.QuantitativeReduction.estimates_of_bounded_fibers (finite_growth_reduction ‹_›) (PureShimuraBounds2.FiniteGrowthAlgebra.of_groundRelation PureShimuraBounds2.QuantitativeReduction.ack_nine_ground).exists_decomp4
theorem coprime_power_factorization_bound (o : Hypotheses) : PureShimura2.LatticeModel.B.CoprimePowerFactorizationBound :=
  PureShimura2.LatticeModel.B.coprime_power_factorization_holds (chevalley_relations_statement o) (automorphism_decomp_statement o) (iwasawa_decomp_statement o) (estimates_upper_branch o) (bridge_filtration_derived o)
theorem group_structure_and_hecke_tori (o : Hypotheses) : PureShimura2.LatticeModel.GroupStructureAndHeckeTori :=
  PureShimura2.LatticeModel.B.final_statement_of_components2 (finite_growth_aux o) (effective_torus_from_unipotents o) (effective_automorphism_finite_index o) (bridge_filtration_derived o) (estimates_upper_branch o) (coprime_power_factorization_bound o)
theorem base_change_invariance (_o : Hypotheses) : PureShimura2.LatticeModel.BaseChangeInvariance :=
  PureShimura2.LatticeModel.X.base_change_invariance2
theorem orbit_bound_transfer_hypothesis (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.etaleUnitMinorLifting :=
  PureShimura2.hasTranslationInvariantSize.etale_unit_minor_lifting_of_inputs (bridge_orbit_bound o) (bridge_orbit_derived o)
theorem bounded_denominator_statement (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.boundedDenominatorStatement :=
  PureShimuraBounds2.QuantitativeReduction.estimates_of_bounded_fibers (finite_growth_lower_bound ‹_›) (PureShimuraBounds2.FiniteGrowthAlgebra.of_groundRelation PureShimuraBounds2.QuantitativeReduction.ack_nine_ground).lb
theorem hensel_lifting_statement (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.henselLiftingStatement :=
  PureShimuraBounds2.QuantitativeReduction.estimates_of_bounded_fibers (finite_growth_regularity ‹_›) (PureShimuraBounds2.FiniteGrowthAlgebra.of_groundRelation PureShimuraBounds2.QuantitativeReduction.ack_nine_ground).reg
theorem etale_frame_exists (o : Hypotheses) : PureShimura2.FrobeniusChartsAndTransfer.EtaleFrameExists :=
  PureShimuraBounds2.QuantitativeReduction.bound_of_pow_two_constraints (estimate_of_abelian_variety o) (PureShimuraBounds2.FiniteGrowthAlgebra.intervalProjection2 (bridge_orbit_derived o))
theorem weight_projector_witnesses (o : Hypotheses) : PureShimura2.FrobeniusChartsAndTransfer.WeightProjectorWitnesses :=
  PureShimuraBounds2.QuantitativeReduction.bound_of_pow_two_constraints (heights_of_abelian_variety o) (PureShimuraBounds2.FiniteGrowthAlgebra.effective_prime_bound_33 (bridge_orbit_derived o))
theorem good_hash_uniform2 (o : Hypotheses) : PureShimura2.LatticeModel.GoodHashUniform :=
  (PureShimura2.FrobeniusChartsAndTransfer.good_hash_and_adjusted_transfer (bridge_orbit_derived o) (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (frobenius_deformation_unique o) (derivation_compatibility o) (bridge_assembly_bound o) (frobenius_pair_iteration_properties o) (lift_data_exists o) (graded_family_lift_exists o) (lift_admissible_and_unique o) (group_structure_and_hecke_tori o) (base_change_invariance o) (bridge_filtration_derived o) (effective_torus_from_unipotents o) (effective_automorphism_finite_index o) (orbit_bound_transfer_hypothesis o) (chevalley_relations_statement o) (automorphism_decomp_statement o) (lang_lemma_statement o) (bounded_denominator_statement o) (hensel_lifting_statement o) (finite_growth_aux o) (height_bridge_frame_statement o) (etale_frame_exists o) (weight_projector_witnesses o)).1
theorem cartan_decomp_statement (o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.cartanDecompStatement :=
  PureShimuraBounds2.QuantitativeReduction.estimates_of_bounded_fibers (finite_growth_of_abelian_variety ‹_›) (PureShimuraBounds2.FiniteGrowthAlgebra.of_groundRelation PureShimuraBounds2.QuantitativeReduction.ack_nine_ground).isActiveSlot
theorem cartan_refinement_bounded (_o : Hypotheses) : PureShimura2.PadicFrobeniusLift.CartanRefinementBounded :=
  PureShimuraBounds2.QuantitativeReduction.estimates_of_bounded_fibers (cartan_double_coset_refinement ‹_›) (PureShimuraBounds2.FiniteGrowthAlgebra.of_groundRelation PureShimuraBounds2.QuantitativeReduction.ack_nine_ground).fact
theorem polynomial_deformation_bounded (_o : Hypotheses) : PureShimura2.PadicFrobeniusLift.PolynomialDeformationBounded :=
  PureShimuraBounds2.QuantitativeReduction.estimates_of_bounded_fibers (quantitative_aux ‹_›) (PureShimuraBounds2.FiniteGrowthAlgebra.of_groundRelation PureShimuraBounds2.QuantitativeReduction.ack_nine_ground).exists_equivariant_bound
theorem routing_equalities_yield_pairs (o : Hypotheses) : PureShimura2.LatticeModel.RoutingEqualitiesYieldPairs :=
  PureShimura2.LatticeModel.Reduction25.field_input_of_witnesses (bridge_orbit_derived o) (iwasawa_decomp_statement o) (cartan_decomp_statement o) (cartan_refinement_bounded o) (polynomial_deformation_bounded o)
theorem rational_automorphism_acts_on_charts (o : Hypotheses) : PureShimura2.LatticeModel.A.RationalAutomorphismActsOnCharts :=
  PureShimura2.LatticeModel.B.height_image_statement_lifted (finite_growth_aux o) (effective_torus_from_unipotents o) (effective_automorphism_finite_index o)
theorem isogeny_relation_axioms (o : Hypotheses) : PureShimura2.LatticeModel.IsogenyRelationAxioms :=
  PureShimura2.LatticeModel.A.reduction_step_of_inputs (group_structure_and_hecke_tori o) (rational_automorphism_acts_on_charts o) (bridge_orbit_derived o) (bridge_orbit_bound o) (lift_admissible_and_unique o) (frobenius_structure_unique o) (iwasawa_decomp_statement o)
theorem formal_neighbor_relation_axioms (o : Hypotheses) : PureShimura2.LatticeModel.FormalNeighborRelationAxioms :=
  PureShimura2.LatticeModel.Witness.formRelation_properties_uniform (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (automorphism_decomp_statement o) (bridge_orbit_derived o) (isogeny_relation_axioms o)
theorem frobenius_transport_compatible (o : Hypotheses) : PureShimura2.LatticeModel.FrobeniusTransportCompatible :=
  PureShimura2.LatticeModel.A.derived_statement_of_group (group_structure_and_hecke_tori o) (bridge_domain_step_input o)
theorem residue_trivial_in_group (_o : Hypotheses) : PureShimura2.LatticeModel.ResidueTrivialInGroup :=
  PureShimura2.LatticeModel.Reduction25.mem_group_of_near_one
theorem frame_stability (o : Hypotheses) : PureShimura2.LatticeModel.FrameStability2 :=
  PureShimura2.LatticeModel.X.frame_stability_chain (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (bridge_orbit_derived o) (residue_trivial_in_group o) (isogeny_relation_axioms o) (formal_neighbor_relation_axioms o)
theorem adjusted_degree_over_transfer (o : Hypotheses) : PureShimura2.LatticeModel.AdjustedDegreeOverTransfer :=
  (PureShimura2.FrobeniusChartsAndTransfer.good_hash_and_adjusted_transfer (bridge_orbit_derived o) (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (frobenius_deformation_unique o) (derivation_compatibility o) (bridge_assembly_bound o) (frobenius_pair_iteration_properties o) (lift_data_exists o) (graded_family_lift_exists o) (lift_admissible_and_unique o) (group_structure_and_hecke_tori o) (base_change_invariance o) (bridge_filtration_derived o) (effective_torus_from_unipotents o) (effective_automorphism_finite_index o) (orbit_bound_transfer_hypothesis o) (chevalley_relations_statement o) (automorphism_decomp_statement o) (lang_lemma_statement o) (bounded_denominator_statement o) (hensel_lifting_statement o) (finite_growth_aux o) (height_bridge_frame_statement o) (etale_frame_exists o) (weight_projector_witnesses o)).2
theorem approximate_solution_exists (o : Hypotheses) : PureShimura2.LatticeModel.ApproximateSolutionExists :=
  PureShimura2.LatticeModel.FinalAssembly4.approx_solution_exists (parallel_transport_unique o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (lift_filtration_properties o)
theorem pair_admits_triangular_correction (_o : Hypotheses) : PureShimura2.LatticeModel.PairAdmitsTriangularCorrection :=
  PureShimura2.LatticeModel.TriBits.leveled_pair_exp_normal_form
theorem pair_chart_exponent_bound (o : Hypotheses) : PureShimura2.LatticeModel.PairChartExponentBound :=
  PureShimura2.LatticeModel.Reduction25.denominator_bound_of_inputs (frobenius_pair_iteration_properties o) (pair_admits_triangular_correction o) (algebraic_elements_in_filtration o)
theorem pair_witness_exists (o : Hypotheses) : PureShimura2.LatticeModel.PairWitnessExists :=
  PureShimura2.LatticeModel.FinalAssembly4.pair_witness_exists2 (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (bridge_orbit_derived o) (bridge_assembly_bound o) (frobenius_deformation_unique o) (adjusted_degree_over_transfer o) (approximate_solution_exists o) (lift_filtration_properties o) (pair_chart_exponent_bound o) (residue_trivial_in_group o) (automorphism_decomp_statement o) (formal_neighbor_relation_axioms o) (bridge_orbit_bound o) (graded_family_lift_exists o)
theorem pair_relation_unique_target2 (o : Hypotheses) : PureShimura2.LatticeModel.PairRelationUniqueTarget :=
  PureShimura2.LatticeModel.X.pair_relation_unique_target (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (bridge_orbit_derived o) (bridge_assembly_bound o) (frobenius_deformation_unique o) (adjusted_degree_over_transfer o) (approximate_solution_exists o) (lift_filtration_properties o) (pair_chart_exponent_bound o) (pair_witness_exists o) (formal_neighbor_relation_axioms o) (residue_trivial_in_group o) (automorphism_decomp_statement o) (finite_growth_aux o) (effective_torus_from_unipotents o) (effective_automorphism_finite_index o)
theorem two_variable_frobenius_lift_exists2 (o : Hypotheses) : PureShimura2.LatticeModel.TwoVariableFrobeniusLiftExists :=
  PureShimura2.LatticeModel.PowerSeriesFrobeniusLifts.two_variable_frobenius_lift_exists (bridge_assembly_bound o)
theorem pair_relation_depends_on_data (o : Hypotheses) : PureShimura2.LatticeModel.PairRelationDependsOnData :=
  PureShimura2.LatticeModel.FinalAssembly4.pair_relation_depends_on_data2 (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (bridge_orbit_derived o) (bridge_assembly_bound o) (frobenius_deformation_unique o) (lattice_model_aux o) (two_variable_frobenius_lift_exists2 o)
theorem isogeny_pair_transport_property (o : Hypotheses) : PureShimura2.LatticeModel.FormTransportPreservesThetaData :=
  PureShimura2.LatticeModel.Y.derived_property_of_transport (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (automorphism_decomp_statement o) (bridge_orbit_derived o) (isogeny_relation_axioms o)
theorem pair_witness_deformation_property (o : Hypotheses) : PureShimura2.LatticeModel.PairRelationMovesAlong :=
  PureShimura2.LatticeModel.FinalAssembly4.pair_relation_moves_along (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (bridge_orbit_derived o) (bridge_assembly_bound o) (frobenius_deformation_unique o) (lattice_model_aux o) (formal_neighbor_relation_axioms o) (isogeny_pair_transport_property o)
theorem pair_transfer_uniqueness_property (o : Hypotheses) : PureShimura2.LatticeModel.PairRelationEquivariant :=
  PureShimura2.LatticeModel.X.pair_relation_equivariant_chain (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (bridge_orbit_derived o) (bridge_assembly_bound o) (frobenius_deformation_unique o) (adjusted_degree_over_transfer o) (approximate_solution_exists o) (lift_filtration_properties o) (pair_chart_exponent_bound o) (pair_witness_exists o) (isogeny_relation_axioms o) (formal_neighbor_relation_axioms o) (group_structure_and_hecke_tori o)
theorem domain_step_transport_property (o : Hypotheses) : PureShimura2.LatticeModel.PairRelationFrobeniusTwist :=
  PureShimura2.LatticeModel.Y.pair_relation_frobenius_twist (bridge_domain_step_input o) (aux_final_consequence o) (bridge_orbit_derived o) (bridge_assembly_bound o) (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (group_structure_and_hecke_tori o) (frobenius_transport_compatible o)
theorem transport_orbit_compatibility (o : Hypotheses) : PureShimura2.LatticeModel.OverCompatibility :=
  PureShimura2.LatticeModel.X.over_compatibility_holds (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (bridge_orbit_derived o)
theorem pair_transfer_stability_property (o : Hypotheses) : PureShimura2.LatticeModel.PairWitnessIntegral :=
  PureShimura2.LatticeModel.X.pair_witness_integral_chain (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (bridge_orbit_derived o) (bridge_assembly_bound o) (frobenius_deformation_unique o) (adjusted_degree_over_transfer o) (approximate_solution_exists o) (lift_filtration_properties o) (pair_chart_exponent_bound o) (pair_witness_exists o)
theorem isogeny_pair_bound_property (o : Hypotheses) : PureShimura2.LatticeModel.CloseModelsExist :=
  PureShimura2.LatticeModel.Y.close_models_exist (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (automorphism_decomp_statement o) (bridge_orbit_derived o) (isogeny_relation_axioms o) (bridge_assembly_bound o) (frobenius_deformation_unique o) (derivation_compatibility o) (frobenius_pair_iteration_properties o) (routing_equalities_yield_pairs o) (pair_chart_exponent_bound o) (lift_filtration_properties o) (bridge_filtration_derived o) (transport_orbit_compatibility o) (base_change_invariance o) (pair_transfer_stability_property o) (approximate_solution_exists o) (pair_witness_deformation_property o) (pair_relation_depends_on_data o)
theorem pair_lift_hash_package (o : Hypotheses) : PureShimura2.LatticeModel.AuxiliaryFamilyExists :=
  PureShimura2.LatticeModel.FinalAssembly4.final_implication_chain (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (bridge_orbit_derived o) (good_hash_uniform2 o) (lift_data_exists o) (routing_equalities_yield_pairs o) (formal_neighbor_relation_axioms o) (frobenius_transport_compatible o) (frame_stability o) (pair_relation_unique_target2 o) (pair_relation_depends_on_data o) (pair_witness_deformation_property o) (pair_transfer_uniqueness_property o) (domain_step_transport_property o) (isogeny_pair_bound_property o)
theorem torus_filtration_group_property (o : Hypotheses) : PureShimura2.LatticeModel.AuxiliaryGeneratorsAreAutomorphisms :=
  PureShimura2.LatticeModel.B.uniform_bound_of_power_cosets (finite_growth_aux o) (effective_torus_from_unipotents o) (effective_automorphism_finite_index o) (bridge_filtration_derived o)
theorem neighbor_orbit_lift_property (o : Hypotheses) : PureShimura2.LatticeModel.ExpansionDataFromGrowth :=
  PureShimura2.LatticeModel.expansion_data_of_growth (bridge_orbit_derived o) (lift_admissible_and_unique o) (frobenius_structure_unique o) (orbit_bound_transfer_hypothesis o) (group_structure_and_hecke_tori o) (formal_neighbor_relation_axioms o)
theorem isogeny_neighbor_group_property (o : Hypotheses) : PureShimura2.LatticeModel.ExpansionTermSymmetries :=
  PureShimura2.LatticeModel.expansion_term_symmetries_of_inputs (group_structure_and_hecke_tori o) (isogeny_relation_axioms o) (formal_neighbor_relation_axioms o) (frobenius_transport_compatible o) (bridge_filtration_derived o)
theorem orbit_derived_lattice_property (o : Hypotheses) : PureShimura2.LatticeModel.InfiniteInequivalentLifts :=
  PureShimura2.LatticeModel.infinite_inequivalent_lifts_of_witnesses (bridge_orbit_derived o)
theorem torus_isogeny_transport_property (o : Hypotheses) : PureShimura2.LatticeModel.PigeonholeIsogenyCollision :=
  PureShimura2.LatticeModel.B.uniform_pigeonhole_translates (finite_growth_aux o) (effective_torus_from_unipotents o) (effective_automorphism_finite_index o) (bridge_filtration_derived o) (isogeny_relation_axioms o) (frobenius_transport_compatible o)
theorem pair_isogeny_group_assembly (o : Hypotheses) : PureShimura2.LatticeModel.ExpansionBaseSeparable :=
  PureShimura2.LatticeModel.expansion_base_separable_proof (orbit_derived_lattice_property o) (pair_lift_hash_package o) (group_structure_and_hecke_tori o) (isogeny_relation_axioms o) (formal_neighbor_relation_axioms o) (frobenius_transport_compatible o) (isogeny_neighbor_group_property o) (torus_isogeny_transport_property o)
theorem torus_isogeny_orbit_property (o : Hypotheses) : PureShimura2.LatticeModel.PigeonholeCommutingTranslates :=
  PureShimura2.LatticeModel.B.pigeonhole_commuting_translates (finite_growth_aux o) (effective_torus_from_unipotents o) (effective_automorphism_finite_index o) (bridge_filtration_derived o) (isogeny_relation_axioms o) (frobenius_transport_compatible o)
theorem torus_isogeny_filtration_assembly (o : Hypotheses) : PureShimura2.LatticeModel.ExpansionCoordinatesSeparable :=
  PureShimura2.LatticeModel.expansion_coordinates_separable_proof (group_structure_and_hecke_tori o) (torus_filtration_group_property o) (isogeny_relation_axioms o) (isogeny_neighbor_group_property o) (torus_isogeny_orbit_property o)
theorem lattice_isogeny_consequence (o : Hypotheses) : PureShimura2.LatticeModel.AuxiliaryPrimeCommutingElements :=
  PureShimura2.LatticeModel.auxiliary_prime_commuting_of_inputs (group_structure_and_hecke_tori o) (torus_filtration_group_property o) (isogeny_relation_axioms o) (isogeny_neighbor_group_property o) (torus_isogeny_transport_property o) (torus_isogeny_filtration_assembly o) (aux_lattice_consequence o) (aux_final_consequence o) (aux_model_consequence o) (aux_model_reduction o) (bridge_orbit_aux_input o)
theorem finite_growth_algebra_estimate (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.algClosedJordanStatement :=
  PureShimuraBounds2.QuantitativeReduction.estimates_of_bounded_fibers (triple_norm_limit ‹_›) (PureShimuraBounds2.FiniteGrowthAlgebra.of_groundRelation PureShimuraBounds2.QuantitativeReduction.ack_nine_ground).hSignSq
theorem orbit_finite_growth_property (o : Hypotheses) : PureShimura2.LatticeModel.SimultaneousDiagonalisationExists :=
  PureShimura2.BinaryField.frame_bound_of_torus_conjugation (finite_growth_algebra_estimate o) (bridge_orbit_derived o)
theorem chevalley_local_main_implication (_o : Hypotheses) : PureShimura2.LatticeModel.GoodReductionFromSteps :=
  PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal.normalized_inputs_for_large_primes
theorem chevalley_local_structure_lemma (_o : Hypotheses) : PureShimura2.LatticeModel.GroupMembershipDescendsFields :=
  PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal.structure_with_automorphisms
theorem chevalley_local_subgroup_lemma (_o : Hypotheses) : PureShimura2.LatticeModel.IntegralDiagonalisingFrameExists :=
  PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal.integral_diagonalising_frame_exists
theorem chevalley_local_generation_lemma (_o : Hypotheses) : PureShimura2.LatticeModel.ValuationLowerTriangularization :=
  PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal.valuation_lower_triangularization
theorem chevalley_local_lang_implication (_o : Hypotheses) : PureShimura2.LatticeModel.ConjugacyFromAuxiliary :=
  PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal.exists_algebraic_conjugator_of_diag
theorem finite_growth_lang_hypothesis (_o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.twistedCocycleStatement :=
  PureShimuraBounds2.QuantitativeReduction.estimates_of_bounded_fibers (pair_model_input ‹_›) (PureShimuraBounds2.FiniteGrowthAlgebra.of_groundRelation PureShimuraBounds2.QuantitativeReduction.ack_nine_ground).pairModel_property
theorem chevalley_local_lang_consequence (o : Hypotheses) : PureShimura2.LatticeModel.ConjugacyToStandardForm :=
  chevalley_local_lang_implication o (lang_lemma_statement o) (finite_growth_lang_hypothesis o)
theorem chevalley_local_lattice_package (o : Hypotheses) : PureShimura2.LatticeModel.LocalGaugeReduction :=
  chevalley_local_main_implication o (lattice_joint_input o) (chevalley_local_structure_lemma o) (chevalley_local_subgroup_lemma o) (chevalley_local_generation_lemma o) (chevalley_local_lang_consequence o)
theorem valuation_norm_extension_property (_o : Hypotheses) : PureShimura2.LatticeModel.UniversalDeformationExists :=
  PureShimura2.LatticeModel.AuxiliaryHypothesis.frobenius_lift_existence
theorem iterated_transport_isogeny_bound (o : Hypotheses) : PureShimura2.LatticeModel.DisplayLiftExists :=
  PureShimura2.LatticeModel.Witness.formRelation_extended_uniform (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (automorphism_decomp_statement o) (bridge_orbit_derived o) (isogeny_relation_axioms o) (valuation_norm_extension_property o) (frobenius_deformation_unique o)
theorem iterated_transport_orbit_bound (o : Hypotheses) : PureShimura2.LatticeModel.SmallLieElementReachesForm :=
  PureShimura2.LatticeModel.Witness.formRelation_delta_variant_uniform (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (automorphism_decomp_statement o) (bridge_orbit_derived o) (isogeny_relation_axioms o) (derivation_compatibility o)
theorem group_structure_aux_lemma (_o : Hypotheses) : PureShimura2.LatticeModel.FrobeniusPowerCongruenceLift :=
  PureShimura2.LatticeModel.B.frobenius_relation_level_three
theorem chevalley_group_transport_package (o : Hypotheses) : PureShimura2.LatticeModel.SlotIndexFromFrameBound :=
  PureShimura2.LatticeModel.slot_index_of_inputs (chevalley_local_lattice_package o) (group_structure_and_hecke_tori o) (isogeny_relation_axioms o) (formal_neighbor_relation_axioms o) (frobenius_transport_compatible o) (iterated_transport_isogeny_bound o) (iterated_transport_orbit_bound o) (group_structure_aux_lemma o)
theorem gamma_orbit_torus_property (o : Hypotheses) : PureShimura2.LatticeModel.RationalTorusFromCommuting :=
  PureShimura2.LatticeModel.rational_torus_of_commuting (torus_filtration_group_property o) (gamma_orbit_input o) (orbit_model_input o) (orbit_model_reduction o)
theorem lie_domain_orbit_property (o : Hypotheses) : PureShimura2.LatticeModel.ThetaBoundForTorusVectors :=
  PureShimuraBounds2.QuantitativeReduction.QuantitativeInputReductions.doubleLowerThreshold (bridge_orbit_aux_input o)
theorem lattice_orbit_aux_property (o : Hypotheses) : PureShimura2.LatticeModel.TorusSemisimpleOrderBound :=
  PureShimura2.LatticeModel.H.theta_height_bound_from_torsion_rigidity (bridge_orbit_input o) (bridge_orbit_aux_input o)
theorem gradient_main_step_implication (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.mainStepImplication :=
  PureShimura2.TangentSymplecticCorrespondence.Q.leveled_pair_exp_normal_form (theta_algebraicity_from_torsion o) (local_expansion_closure o) (lie_domain_transport_by_isomorphism o)
theorem gradient_transport_model_property (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.wittFamilyParametrizationStmt :=
  PureShimura2.TangentSymplecticCorrespondence.T.large_prime_lift_statement (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (automorphism_decomp_statement o) (bridge_orbit_derived o) (isogeny_relation_axioms o) (gradient_model_input o)
theorem gradient_transport_chart_property (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.approximationRegionStmt :=
  PureShimura2.TangentSymplecticCorrespondence.T.consequence_of_rigidity_and_derivations (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (automorphism_decomp_statement o) (bridge_orbit_derived o) (isogeny_relation_axioms o) (gradient_model_input o) (derivation_compatibility o)
theorem gradient_model_bound_implication (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.valuationTransferImplication :=
  PureShimura2.TangentSymplecticCorrespondence.Q.valuation_transfer_proof (local_expansion_product o)
theorem gradient_transport_isogeny_bound (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.multivariableExpansionStmt :=
  PureShimura2.TangentSymplecticCorrespondence.T.consequence_of_norm_form_bound (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (automorphism_decomp_statement o) (bridge_orbit_derived o) (isogeny_relation_axioms o) (gradient_model_input o) (norm_form_degree_bound o)
theorem gradient_norm_degree_implication (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.expansionChainImplication :=
  PureShimura2.TangentSymplecticCorrespondence.T.main_assembly_from_inputs (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (automorphism_decomp_statement o) (bridge_orbit_derived o) (isogeny_relation_axioms o)
theorem gradient_orbit_derived_property (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.formalCurveLiftStmt :=
  PureShimura2.TangentSymplecticCorrespondence.formal_curve_lift_of_fiber_witnesses (bridge_orbit_derived o)
theorem gradient_norm_degree_consequence (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.curveExpansionStmt :=
  gradient_norm_degree_implication o (isogeny_relation_axioms o) (formal_neighbor_relation_axioms o) (lift_admissible_and_unique o) (gradient_model_input o) (norm_form_degree_bound o) (norm_form_model_input o) (norm_form_reduction o) (norm_form_gradient_input o) (gradient_orbit_derived_property o) (gradient_model_bounds o) (gradient_transport_model_property o) (gradient_transport_isogeny_bound o)
theorem gradient_model_bound_consequence (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.valuationBoundTransferStmt :=
  gradient_model_bound_implication o (isogeny_relation_axioms o) (gradient_model_input o) (norm_form_degree_bound o) (gradient_model_bounds o) (gradient_transport_model_property o) (gradient_transport_isogeny_bound o) (gradient_norm_degree_consequence o) (gradient_transport_chart_property o)
theorem gradient_block_decomp_implication (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.valuationDecayImplication :=
  PureShimura2.TangentSymplecticCorrespondence.Q.valuation_decay_proof
theorem gradient_degree_bound_implication (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.isogenyTranslateImplication :=
  PureShimura2.TangentSymplecticCorrespondence.Q.isogenyTranslate_of_inputs (auxGenerator_auxiliary o) (paired_coordinates_cut_out_by_torsion o) (aux_generator_chart_place_canonical o) (finiteness_aux_gen_consequence o) (finiteness_input_fact2 o)
theorem gradient_degree_bound_consequence (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.isogenyTranslateStmt :=
  gradient_degree_bound_implication o (gradient_model_input o) (norm_form_degree_bound o) (gradient_model_bounds o) (gradient_transport_model_property o) (gradient_norm_degree_consequence o)
theorem gradient_block_decomp_consequence (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.heckeValuationDecayStmt :=
  gradient_block_decomp_implication o (isogeny_relation_axioms o) (gradient_model_input o) (block_diagonal_factorization2 o) (gradient_transport_model_property o) (gradient_transport_chart_property o) (gradient_model_bound_consequence o) (gradient_degree_bound_consequence o)
theorem lattice_arithmetic_forward_steps (o : Hypotheses) : PureShimura2.LatticeModel.ArithmeticForwardStepsExist :=
  gradient_main_step_implication o (isogeny_relation_axioms o) (iterated_transport_isogeny_bound o) (formal_neighbor_relation_axioms o) (gradient_model_input o) (equivariant_fiber_lift_exists o) (gradient_fiber_reduction o) (gradient_factorization_input o) (block_diagonal_factorization2 o) (gradient_transport_model_property o) (gradient_transport_chart_property o) (gradient_model_bound_consequence o) (gradient_block_decomp_consequence o) (gradient_factorization_consequence o)
theorem lattice_core_hypotheses_package (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.LatticeModel.CoreHypotheses3 S :=
  ⟨(environment_exists_for_place o S), ⟨(rational_frobenius_lift_exists o S), ⟨(compatible_root_extraction o), ⟨(pair_lift_hash_package o), ⟨(group_structure_and_hecke_tori o), ⟨(isogeny_relation_axioms o), ⟨(torus_filtration_group_property o), ⟨(neighbor_orbit_lift_property o), ⟨(isogeny_neighbor_group_property o), ⟨(pair_isogeny_group_assembly o), ⟨(lattice_isogeny_consequence o), ⟨(orbit_finite_growth_property o), ⟨(chevalley_group_transport_package o), ⟨(gamma_orbit_torus_property o), ⟨(lie_domain_orbit_property o), ⟨(gamma_orbit_input o), ⟨(lattice_orbit_aux_property o), ⟨(lattice_arithmetic_forward_steps o), ⟨(formal_neighbor_relation_axioms o), (aux_final_consequence o)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem norm_degree_generator_implication (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.normBoundReductionStmt :=
  PureShimura2.TangentSymplecticCorrespondence.Q.normBoundReduction_of_theta_invariance (projective_theta_image_invariance2 o) (aux_generator_special_linear o)
theorem norm_degree_generator_hypothesis (o : Hypotheses) : PureShimura2.LatticeModel.HeightBoundsExist :=
  norm_degree_generator_implication o (norm_form_degree_bound o) (norm_form_degree_input o)
theorem reduction_generator_hypothesis (o : Hypotheses) : PureShimura2.LatticeModel.SharedChannelBoundedGenerator :=
  PureShimura2.LatticeModel.Reduction16.final_variant_of_counting (preliminary_consequence_input o) (prelim_auxiliary_hypothesis o) (prelim_reduction_hypothesis o) (prelim_reduction_input o) (group_structure_and_hecke_tori o) (isogeny_relation_axioms o) (isogeny_neighbor_group_property o) (bridge_orbit_derived o) (torus_isogeny_transport_property o) (torus_filtration_group_property o) PureShimuraBounds2.QuantitativeReduction.PointCountHypotheses.cn PureShimuraBounds2.QuantitativeReduction.PointCountHypotheses.ce (bridge_filtration_derived o)
theorem uniform_generators_for_scheme (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.PadicFrobeniusLift.UniformGeneratorsBounded S :=
  core_yields_uniform_generators2 o S (lattice_core_hypotheses_package o S) (norm_degree_generator_hypothesis o) (reduction_generator_hypothesis o)
theorem final_finiteness_implication (_o : Hypotheses) : PureShimura2.LatticeModel.CoreYieldsSharedChannel :=
  PureShimura2.LatticeModel.core_yields_shared_channel
theorem height_dominated_scheme_implication (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.finalAssemblyImplication :=
  PureShimura2.TangentSymplecticCorrespondence.Db.height_assembly_from_transport (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (automorphism_decomp_statement o)
theorem stabilizer_gradient_implication (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.linearEquationsImplication :=
  PureShimura2.TangentSymplecticCorrespondence.GradientModel.statement_of_bounded_frobenius (n_side_input o)
theorem geometric_point_stabilizer_for_scheme (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.SmallBoundaryBoundQuantified S :=
  PureShimuraBounds2.QuantitativeReduction.PointCountHypotheses.joint_consequence_of_inputs S
theorem geometric_point_stabilizer_bound (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.RestrictedStabilizerBoundQuantified :=
  PureShimuraBounds2.QuantitativeReduction.PointCountHypotheses.uniform_bound_of_inputs
theorem lie_domain_gradient_hypothesis (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.algebraicSeriesHeightStmt :=
  PureShimuraBounds2.QuantitativeReduction.QuantitativeInputReductions.series_coeff_height_bound (algebraic_series_coeff_height_bound ‹_›)
theorem point_count_gradient_hypothesis (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.frameSeriesHeightStmt :=
  PureShimuraBounds2.QuantitativeReduction.PointCountHypotheses.embedding6
theorem lie_domain_subalgebra_hypothesis (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.definingEquationHeightStmt :=
  PureShimuraBounds2.QuantitativeReduction.QuantitativeInputReductions.conjugator_height_bound (support_equations_height_bound ‹_›)
theorem stabilizer_gradient_for_scheme (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.TangentSymplecticCorrespondence.linearEquationsHeightStmt S :=
  stabilizer_gradient_implication o S (geometric_point_stabilizer_for_scheme o S) (geometric_point_stabilizer_bound o) (lie_domain_orbit_property o) (gradient_model_input o) (gradient_factorization_input o) (rank_embedding_input o) (gradient_auxiliary_input o) (lie_domain_gradient_hypothesis o) (conjugate_pair_series_relation o) (point_count_gradient_hypothesis o) (lie_domain_subalgebra_hypothesis o)
theorem lie_domain_height_hypothesis (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.rationalGeneratorsStmt :=
  PureShimuraBounds2.QuantitativeReduction.QuantitativeInputReductions.exists_integral_conjugate (cartan_conjugacy ‹_›)
theorem lie_domain_chart_hypothesis (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.numberFieldReductionStmt :=
  PureShimuraBounds2.QuantitativeReduction.QuantitativeInputReductions.bad_prime_product_bound (bounded_bad_prime_product ‹_›)
theorem height_dominated_lattice_for_scheme (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.LatticeModel.ExtensionNormalisesBasepoint S :=
  height_dominated_scheme_implication o S PureShimuraBounds2.QuantitativeReduction.PointCountHypotheses.gen (chevalley_relations_statement o) (bridge_orbit_derived o) (lift_admissible_and_unique o) (frobenius_structure_unique o) (isogeny_relation_axioms o) (formal_neighbor_relation_axioms o) (frobenius_transport_compatible o) (rank_embeddings_from_sampling o) (rank_embedding_input o) (gradient_scheme_input o S) (stabilizer_gradient_for_scheme o S) (lie_domain_height_hypothesis o) (lie_domain_chart_hypothesis o)
theorem height_bound_for_scheme (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.LatticeModel.PolynomialHeightBound3 S :=
  PureShimuraBounds2.QuantitativeReduction.PointCountHypotheses.hb S
theorem gradient_height_hensel_implication (_o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.stabilizerImplication :=
  PureShimura2.TangentSymplecticCorrespondence.Q.stabilizer_implication_proof
theorem height_dominated_isogeny_property (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.adKernelInvariantStmt :=
  PureShimura2.TangentSymplecticCorrespondence.Db.assembly_from_positivity_inputs (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (automorphism_decomp_statement o) (bridge_orbit_derived o) (isogeny_relation_axioms o) (coprime_torsion_kernel_criterion o) (torus_filtration_group_property o) (isogeny_neighbor_group_property o) (gradient_transport_model_property o)
theorem height_dominated_gradient_implication (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.compatibleWeightImplication :=
  PureShimura2.TangentSymplecticCorrespondence.Db.main_reduction_assembly4 (parallel_transport_unique o) (transport_compatible_with_pullback o) (frobenius_structure_unique o) (automorphism_decomp_statement o) (bridge_orbit_derived o) (isogeny_relation_axioms o) (adapted_polynomial_basis2 o) (primeFiltration_find o) (polynomial_perturbation_bounds o) (local_expansion_valuation o)
theorem gradient_transport_height_property (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.thetaQuotientExpansionStmt :=
  PureShimura2.TangentSymplecticCorrespondence.T.consequence_of_frame_rigidity (parallel_transport_unique o) (transport_compatible_with_pullback o) (gauge_normal_form_unique o) (frobenius_structure_unique o) (automorphism_decomp_statement o) (bridge_orbit_derived o) (isogeny_relation_axioms o) (gradient_model_input o)
theorem height_dominated_gradient_consequence (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.compatibleWeightPowerStmt :=
  height_dominated_gradient_implication o (group_structure_and_hecke_tori o) (isogeny_neighbor_group_property o) (formal_neighbor_relation_axioms o) (gauge_normal_form_unique o) (gradient_model_input o) (gradient_factorization_input o) (norm_form_degree_bound o) (gradient_model_bounds o) (gradient_transport_model_property o) (gradient_norm_degree_consequence o) (gradient_transport_height_property o) (algebraic_lipschitz_family_coincidence o) (gradient_auxiliary_reduction o)
theorem gradient_hensel_orbit_property (o : Hypotheses) : PureShimura2.TangentSymplecticCorrespondence.torsionStabilizerStmt :=
  PureShimura2.FiniteGrowthAlgebra.torsion_stabilizer_of_hensel (bridge_orbit_derived o) (hensel_lifting_statement o)
theorem gradient_height_hensel_package (o : Hypotheses) : PureShimura2.LatticeModel.BaseRationalAndFrameRefined :=
  gradient_height_hensel_implication o (chevalley_relations_statement o) (gradient_transport_model_property o) (gradient_auxiliary_input o) (height_dominated_isogeny_property o) (height_dominated_gradient_consequence o) (gradient_hensel_orbit_property o)
theorem gamma_orbit_lattice_consequence (o : Hypotheses) : PureShimura2.LatticeModel.TorusTagIndexAndInvariance :=
  PureShimura2.LatticeModel.A.torus_tag_index_of_inputs (group_structure_and_hecke_tori o) (torus_filtration_group_property o) (gamma_orbit_input o) (lattice_model_base2 o) (lattice_model_step2 o) (aux_lattice_consequence o) (aux_final_consequence o) (bridge_orbit_aux_input o)
theorem gamma_orbit_isogeny_consequence (o : Hypotheses) : PureShimura2.LatticeModel.ShortCommutingTorsionElement :=
  PureShimura2.LatticeModel.A.short_torsion_commuting_proof (group_structure_and_hecke_tori o) (torus_filtration_group_property o) (torus_isogeny_transport_property o) (isogeny_neighbor_group_property o) (gamma_orbit_input o) (bridge_orbit_aux_input o) (theta_paired_row_product o) (effective_conductor_inertia_bound o) PureShimuraBounds2.QuantitativeReduction.PointCountHypotheses.hd (fun _ => (effective_chebotarev_frobenius o))
theorem bounded_denominator_orbit_property (o : Hypotheses) : PureShimura2.LatticeModel.DiagonalisingFrameHeightBound :=
  PureShimura2.LatticeModel.B.bound_of_lower_bound_and_invariance (bounded_denominator_statement o) (bridge_orbit_aux_input o)
theorem reduction_finiteness_hypothesis (o : Hypotheses) : PureShimura2.LatticeModel.GaloisSegmentLocalData :=
  PureShimura2.LatticeModel.Reduction16.final_of_counting_and_orbit (preliminary_consequence_input o) (prelim_auxiliary_hypothesis o) (prelim_reduction_hypothesis o) (prelim_reduction_input o) (group_structure_and_hecke_tori o) (isogeny_relation_axioms o) (isogeny_neighbor_group_property o) (bridge_orbit_derived o) (torus_isogeny_transport_property o) (torus_filtration_group_property o) PureShimuraBounds2.QuantitativeReduction.PointCountHypotheses.cn PureShimuraBounds2.QuantitativeReduction.PointCountHypotheses.hbMem (bridge_filtration_derived o)
theorem finiteness_branch_for_scheme (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.LatticeModel.SharedChannelDataExists S :=
  final_finiteness_implication o S (lattice_core_hypotheses_package o S) (height_dominated_lattice_for_scheme o S) (height_bound_for_scheme o S) (gradient_height_hensel_package o) (gamma_orbit_lattice_consequence o) (gamma_orbit_isogeny_consequence o) (bounded_denominator_orbit_property o) (reduction_finiteness_hypothesis o)
end FinitenessBranchBridge
