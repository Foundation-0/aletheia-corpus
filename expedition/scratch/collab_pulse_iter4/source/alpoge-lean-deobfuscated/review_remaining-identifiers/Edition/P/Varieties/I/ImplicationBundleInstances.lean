/- Reading edition
Assembles previously proved component lemmas into the structures packaging equation-law
implications, frame implications and valuation-model implications.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.S.SaturationAndTangentSpaceLaws
import P.Varieties.G.GeneratorIdealLaws
import P.AdditionalResults.P.PolynomialIdealScalarExtensionDescent
import P.Varieties.L.LinearSubstitutionMoveLemmas
import P.Varieties.C.CanonicalDataUnderLinearChanges
import P.Varieties.J.JacobianCriteriaUnderCoordinateChanges
import P.AdditionalResults.C.CramerQuotientRowBounds
import P.Varieties.Z.ZeroEstimateFromSubfoliation
import P.Varieties.L.LocalPrimeComponentFromCombination
import P.Varieties.L.LciNullstellensatzSaturation
import P.Varieties.G.GenerationFromSaturationAndGenerators
import P.Varieties.C.CanonicalRelationEvaluation
import P.Varieties.P.ProjectiveNullstellensatzProof
import P.Varieties.G.GenericSyzygyBasis
import P.Varieties.G.GridBoundaryFromGeneratorLaws
import P.Varieties.C.CofiniteReductionFromGenerators
import P.Varieties.R.RegularityFromLinearForms
import P.Varieties.G.GenericRegularLinearForm
import P.Varieties.J.JacobianMinorCompleteIntersections
import P.Varieties.G.GenericSmoothLiftAssembly
import P.Varieties.G.GenericNiceLiftSpecialization
import P.Varieties.N.NiceInvarianceAssembly
import P.Varieties.R.RelationMapAndSpreadingOut
import P.Varieties.I.IntegralLiftsAndNondegenerateSpreading
import P.Varieties.G.GenericDerivationTransferSyzygies
import P.AdditionalResults.S.SaturationOfHomogeneousGeneratorIdeals
import P.Varieties.G.GaussianRayAgreementProof
import P.Varieties.R.RayAgreementFromCombinationSystem
import P.Varieties.L.LocalRationalityOnSmoothCones
import P.Varieties.H.HomogeneousVectorFieldExtraction
import P.Varieties.U.UniversalFormEliminationData
import P.Varieties.A.ActionLawsFromSpecialization
import P.Varieties.S.SlicePolynomialLawsFromWittPairs
import P.Varieties.D.DeterminantFormLaws
import P.Varieties.A.AlternatingFormsAsDeterminants
import P.Varieties.M.ModelInvarianceUnderSymmetries
import P.Varieties.N.NiceFormGenericDescent
import P.Varieties.G.GoodReductionGLInvariance
import P.Varieties.S.SubstitutionSaturationAssembly
import P.Varieties.G.GenericCoordinateChangeDerivatives
import P.Varieties.V.ValuationUnitCoefficientLemmas
import P.Varieties.B.BaseFrameAssembly
import P.Varieties.F.FiniteLogReductionChartsAssembly
import P.Varieties.A.AnalyticArcsFromRadiusFlow
import P.Varieties.A.AnalyticFamilyBlockLifts
import P.AdditionalResults.M.MetricSchwarzDiskBoundTransfer
import P.Varieties.E.EnergyTransversalityCondition
import P.AdditionalResults.E.EnergyInvarianceUnderSubstitution
import P.Varieties.G.GramBoundByCoefficientMinors
import P.Varieties.N.NormalizedDerivativeGrowthFromFlow
import P.Varieties.C.ChartEnergyDeterminantBound
import P.Varieties.E.EnergyValuationBoundsAssembly
import P.Varieties.F.FiniteSubfieldDerivationDescent
import P.Varieties.F.FrameExistenceFromReduction
import P.Varieties.S.SpecializationOfTransformedForms
import P.Varieties.G.GenericToUniformConstant
import P.Varieties.C.CoefficientSpecializationAndReduction
import P.Varieties.S.SmoothCanonicalClassExistence
import P.Varieties.C.CanonicalValuationLaws
import P.Varieties.F.FlatImpliesReductionFromEquations
import P.Varieties.L.LciReductionViaFlatness
import P.Varieties.D.DerivationIntegralityCriterion
import P.Varieties.G.GenericPointPrimeIdealCriterion
import P.Varieties.C.ConstantFieldLemma
import P.Varieties.C.CanonicalFormUniqueness
import P.Varieties.F.FrameOverValuationRing
import P.Varieties.R.RatioValuationBoundAssembly
import P.Varieties.S.SeparationByPointsFromLaws
import P.Varieties.V.ValuationSubringIdealCompatibility
import P.Varieties.G.GoodModelIdealTransport
import P.Varieties.G.GoodModelRigidityProof
import P.Varieties.N.NilpotentStabilizerTrivial
import P.Varieties.T.TorusActionLevelBounds
import P.Varieties.S.StabilizerJordanDecomposition
import P.Varieties.S.StabilizerExponentFromRigidity
import P.Varieties.I.IntegralSpanFromDeterminantRepresentation
import P.Varieties.S.SmoothReductionFromModels
import P.Varieties.I.IdealFromAlternatingFormProof
import P.Varieties.B.BoundedHeightStabilizingMatrix
import P.Varieties.S.SpreadingOutUniformBounds
import P.Varieties.C.CodeSizeBoundsFromActionLaws
import P.Varieties.M.ModelHeightBoundAssembly
import P.Varieties.G.GlobalGoodModelExistence
import P.Varieties.S.SzpiroFromLocalEquivalence
import P.Varieties.S.SzpiroImpliesFormFiniteness

namespace ProjectiveVarieties2

theorem equation_law_implications : EquationLawImplications where
  hEquationLaws := saturationLaws_holds
  hEvaluationLaws := generator_laws_proof
  hDerivativeLaws := ideal_scalar_extension_descent
  hSubstitutionStep := moveLaws_of_substLaws
  hEquationTransfer := canonicalMoveTransfer_holds
  hSmooth9 := jacobian_criteria_of_move_eq
  cramer := cramer_quotient_bound
  spanningFamily := zero_estimate_of_subfoliation
  hCramerAux := local_prime_component_of_combination
  radical := nullstellensatz_of_inputs
  saturation6 := generates_of_saturation_laws
  hEvaluationTransfer := canonical_relation_proof
  hSolutions := projective_nullstellensatz_proof
  solutions := generic_syzygy_basis
  free := grid_boundary_of_generator_laws
  generatorForms := cofinite_reduction_of_generators
  hRegularityAux := regularity_bound_proof
  reg := weighted_simplex_of_generator_laws
  hRegularityTransfer := generic_complete_intersection_proof
  hGluingAux := generic_smooth_lift_of_laws
  hNiceAux := generic_nice_lift_of_laws
  hNice := nice_invariance
  hLocalModel := smooth_spreads_out_of_laws
  hLocalTransfer := nondegenerate_of_generatorLaws
  auxiliaryFact := transfer_rigidity_generic
  hChartAux4 := saturation_of_homogeneous_generators
  chart2 := gaussian_ray_agreement
  divides := ray_agreement_of_combination_system
  buildTransferData := local_rationality_on_cone_proof
  applyIntegralityTransfer := homogeneous_vector_field_proof

theorem algebraic_component_inputs : FrameImplications where
  core3 := action_laws_holds
  baseData6 := slice_polynomial_laws_hold
  auxiliaryData3 := determinant_form_laws
  elimination2 := elimination_exists
  tangentInput := determinant_representation_of_laws
  leftInput := good_reduction_gl_invariant_of_forms
  rightInput := nice_form_generic_descent
  combineInputs := nice_form_invariance_proof
  tangent := derivation_eq_matrix_action_of_laws
  liftCriterion := exists_substitution_of_trans_and_lift
  action3 := derivative_control_of_substitution
  base := base_of_substitution_and_derivatives
  partialDiagonalSum := main_theorem_of_inputs3
  radiusFlowReduction := analytic_arc_of_radius_flow
  formLaws := analytic_family_block_lift_proof
  diskBound2 := disk_bound_of_schwarz_disk_bound
  positive := derivation_bound_of_coefficients
  energyInvariance := energy_substitution_invariance
  coefficientMinorBound := gram_estimate_of_form_laws
  derivativeGrowth := implication_of_size_bounds
  chartEnergyBound := bounds_of_smooth_form_witness
  core := core_of_energy_and_chart_bounds
  coefficientDerivativeMatrix := coefficient_derivative_matrix_of_core
  integral_log_tensor_expansion := valuation_frames_of_derivative_bounds
  specialize4 := transformed_size_of_specialization
  exists_finite_prime_cover := generic_to_uniform_constant
  interp := geometric_point_of_frames
  canonicalClassFromInputs := smooth_canonical_class_exists

theorem valuation_model_implications : ValuationModelImplications where
  derivationBase := val_laws_proof
  pointData2 := flat_implies_reduction
  derivationData := lci_reduction_of_input_bundle
  derive := derivation_extension_criterion2
  equationLaws := prime_contains_relations_of_smooth
  constant := ratio_constant_of_equation_laws
  ratio := canonical_form_uniqueness_proof
  baseReduction := frame_over_valuation_ring
  deriveConclusion := ratio_valuation_bound_holds
  sep := separated_by_points
  closure := ideal_base_change_of_field_extension_laws
  pointCriterion := good_model_laws_proof
  separationCriterion := good_model_rigidity_proof
  generators9 := nilpotent_stabilizer_trivial
  stabilizer3 := level_bounds_of_action_laws
  stabilizer4 := stabilizer_jordan_of_action_laws
  diagonal_equalizer_stable := stab_of_rigidity_and_jordan
  stabilizerInput := integral_span_of_determinant_rep
  stabilizerReduction := smooth_reduction_of_model
  stabilizerProperty := ideal_from_alternating_form_proof
  rootSizeReduction := bounded_stabilizing_matrix_of_inputs
  eq_one_of_inertia_finite_order := uniform_constant_of_generic
  reductionLemma2 := foundational_bounds_of_action_laws
  decomposition2 := integral_bound_of_extension_bound
  global := global_good_model_exists
  importedHypersurfaceSzpiroProof := height_bound_of_local_equivalence
  second_companion := second_companion_of_szpiro

end ProjectiveVarieties2
