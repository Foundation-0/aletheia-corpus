/- Reading edition
Assembles the proven reduction lemmas into a package of inputs and derives four
uniformisation statements, namely modular realisations, minimal Lie data existence,
minimality and bounded algebraic relations.
-/

import Mathlib
import P.MixedShimura.M.ModularRealizationAndLieDataPackage
import P.MixedShimura.F.FiniteAnalyticLiftsOfInvariantValues
import P.MixedShimura.U.UpperHalfPlaneMatrixGrowthEstimates
import P.MixedShimura.H.HermitianTraceFormsAndSecondDerivatives
import P.MixedShimura.S.StandardSymplecticRepresentation
import P.MixedShimura.H.HermitianRepresentationSumsAndTensors
import P.MixedShimura.H.HolomorphicCompositionAndRepresentationProjection
import P.MixedShimura.C.ConjugationActionAndMonodromySpan
import P.MixedShimura.M.MatrixCoefficientAlgebraTranslation
import P.MixedShimura.R.RationalStructureOfRealMatrixSpans
import P.MixedShimura.M.MonodromyInvariantPairingsAndRationalSpans
import P.MixedShimura.H.HeisenbergFormAndCauchyRiemann
import P.MixedShimura.R.RationalFunctionalsOnRealMatrices
import P.MixedShimura.T.TraceFormProjectionOnComplexSpan
import P.MixedShimura.S.SiegelBlockDerivativesAndSymmetry
import P.MixedShimura.S.ShiftedPathsAndLiftCompatibility
import P.MixedShimura.U.UnipotentConjugationFrames
import P.MixedShimura.R.RealAnalyticSiegelGraphMaps
import P.MixedShimura.A.AnalyticSubalgebrasAndExponentialGrowth
import P.MixedShimura.H.HomogeneousInvariantsSymplecticAdjoint
import P.MixedShimura.B.BlockMatrixEvaluationKernel
import P.MixedShimura.E.ExponentialGrowthBoundsAndAlgebraicRelations
import P.MixedShimura.E.ExponentialGrowthClosureAndAdmissibility
import P.MixedShimura.P.PolynomialGrowthOnSiegelDomain
import P.MixedShimura.R.RatioCoordinateInvarianceAndChartAssembly
import P.MixedShimura.S.SymplecticImaginaryPartEstimates
import P.MixedShimura.T.ThetaGradientNondegeneracy
import P.MixedShimura.S.SymmetricElementaryMatricesAndChartAssembly
import P.MixedShimura.A.AlgebraicGermAndMatrixSpanReductions
import P.MixedShimura.P.PeriodGraphColumnsAndEvaluationRank
import P.MixedShimura.T.TranscendenceBasesOverSubfields
import P.MixedShimura.L.LocalAnalyticInverseConsequence
import P.MixedShimura.A.AnalyticDerivationsAndLocalConstancy
import P.MixedShimura.A.AlgebraicAnalyticFunctionGerms
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem jetIndex_package  : JetIndex where
  hPAux4 := MixedShimura2.AnalyticUniformization.P.lift_condition_of_analytic_inputs
  hPGrading := MixedShimura2.AnalyticUniformization.P.connected_lift_consequence
  hProjEmbed := MixedShimura2.AnalyticUniformization.P.embed2
  hPEmbedStep := MixedShimura2.AnalyticUniformization.P.polynomial_relation_of_finite_lifts
  hBlockBase := MixedShimura2.AnalyticUniformization.imaginary_ratio_estimate
  hJoinStep := MixedShimura2.AnalyticUniformization.matrix_growth_of_half_plane_bounds
  hStep52 := MixedShimura2.AnalyticUniformization.hermitian_length_from_inputs
  hUniform13 := MixedShimura2.AnalyticUniformization.StandardSymplecticRep.standard_rep_from_inputs
  hHT := MixedShimura2.AnalyticUniformization.rep_closed_sum_tensor
  hDZeroBase := MixedShimura2.AnalyticUniformization.matrix_coefficients_from_inputs
  hLimitInput2 := MixedShimura2.AnalyticUniformization.local_algebraicity
  hTripleNormLimit := MixedShimura2.AnalyticUniformization.representation_projection_from_inputs
  hSmallHeight := MixedShimura2.AnalyticUniformization.monodromy_means_from_inputs
  hHeightTail := MixedShimura2.AnalyticUniformization.period_difference_span_proof
  hHeightMain := MixedShimura2.AnalyticUniformization.monodromy_span_statement_proof
  hCore12 := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.co
  hConstBase := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.freeze_coefficients_from_algebra_proof
  hDiscBound := MixedShimura2.AnalyticUniformization.monodromy_normalizes_proof
  hAnalytic23 := MixedShimura2.AnalyticUniformization.bounded_descended_sections
  hJAux8 := MixedShimura2.AnalyticUniformization.shift_exists_from_inputs
  hHeightAux7 := MixedShimura2.AnalyticUniformization.invariant_projection_from_inputs
  hHeightStep := MixedShimura2.AnalyticUniformization.invariant_center_from_inputs
  hOrbitBase2 := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.coboundary_modulo_submodule_proof
  hD0 := MixedShimura2.AnalyticUniformization.rational_duality_from_inputs
  hAuxBase := MixedShimura2.AnalyticUniformization.difference_span_stable_from_inputs
  hOneLeW4 := MixedShimura2.AnalyticUniformization.eval_degree_from_pair_bounds
  hHeightCombine := MixedShimura2.AnalyticUniformization.invariant_functional_bound_from_inputs
  hAckSourceAux := MixedShimura2.AnalyticUniformization.heisenberg_vanishing_proof
  hPowDiv3 := MixedShimura2.AnalyticUniformization.normalized_lift_proof
  hConstStep := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.counting_to_relations_step_proof
  hConstMain := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.cocycle_assembly_proof
  hRStep3 := MixedShimura2.AnalyticUniformization.SymplecticGrowth.derivative_formula_from_inputs
  hRBase := MixedShimura2.AnalyticUniformization.SymplecticGrowth.pairing_le_neg_trace
  hRDerived := MixedShimura2.AnalyticUniformization.SymplecticGrowth.lift_assembly_from_inputs
  hSymmBound := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.minimality_from_inputs_proof
  hRBound11 := MixedShimura2.AnalyticUniformization.SymplecticGrowth.germ_existence_from_inputs
  hEntropy2 := MixedShimura2.AnalyticUniformization.SymplecticGrowth.tangent_statement_from_inputs
  hDerivedBound := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.arithmetic_action_compatibility
  hEmbedBound := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.constant_parameters_from_inputs_proof
  hCubeBound5 := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.compatible_symplectic_from_inputs_proof
  hStepBound6 := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.log_derivative_upper_from_inputs_proof
  hLogLower9 := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.trace_form_assembly_proof
  hCubeLog := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.centralizer_assembly_proof
  hFourthBound2 := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.graph_kernel_assembly_proof
  hRootBound4 := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.eq_top_of_base_and_generator_mem
  hRootOfPow := MixedShimura2.AnalyticUniformization.P.exists_root_of_pow_eq
  hPFirst := MixedShimura2.AnalyticUniformization.P.nonvanishing_locus_preconnected
  hCMStatement := MixedShimura2.AnalyticUniformization.theta_ratio_closure
  hLink2 := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.theta_tensor_power_properties
  hDerived8 := MixedShimura2.AnalyticUniformization.ground_chart_assembly
  hRJoint := MixedShimura2.AnalyticUniformization.SymplecticGrowth.estimate_of_level_and_lift_inputs
  hRSymm := MixedShimura2.AnalyticUniformization.SymplecticGrowth.growth_estimate_of_matrix_bounds
  hPHeight := MixedShimura2.AnalyticUniformization.P.algebraic_of_invariant_analytic
  hCombined4 := MixedShimura2.AnalyticUniformization.admissible_algebra_implication
  hFinalStep := MixedShimura2.AnalyticUniformization.theta_gradient_statement_holds
  hStage7 := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.chart_level_assembly
  hPReduction := MixedShimura2.AnalyticUniformization.P.extend_by_inverse_family
  hQMain := MixedShimura2.AnalyticUniformization.Q.analyticity_and_normal_sums
  hPDisc := MixedShimura2.AnalyticUniformization.P.extended_family_consequence
  hPCount := MixedShimura2.AnalyticUniformization.P.zariski_closure_is_submonoid
  hEntropyBase2 := MixedShimura2.AnalyticUniformization.linear_fiber_change_condition
  hQInput := MixedShimura2.AnalyticUniformization.Q.polynomial_bezout_preparation
  hQStep4 := MixedShimura2.AnalyticUniformization.Q.hExistsDirection
  hGlobalInput := MixedShimura2.AnalyticUniformization.split_transcendence_basis
  hLocalInput2 := MixedShimura2.AnalyticUniformization.analytic_algebraicity_from_inverse
  hLocalAux7 := MixedShimura2.AnalyticUniformization.local_inverse_consequence
  hWInput := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.matrix_basis_from_analytic_ring_proof
  hCountStep2 := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.local_constancy_from_analytic_ring_proof
  hQBound17 := MixedShimura2.AnalyticUniformization.Q.derivation_kernel_of_local_constancy
  hQCount := MixedShimura2.AnalyticUniformization.Q.block_vector_span_propagation
  hTailInput := MixedShimura2.AnalyticUniformization.evaluation_rank_and_conjugation
  hWBound7 := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.algebraic_analytic_assembly_proof

theorem analytic_inputs (c : Siegel2.AnalyticUniformization.Core) (m : Siegel2.AnalyticUniformization.ImportedModel) (G : GeometricAndArithmeticHypotheses) (fl : auxiliaryForms) (reducedPoly : Inputs2) (fb : factorization3) : hasModularRealizations ∧ MinimalLieDataExists ∧ MinimalLieAlgebraLeast ∧ BoundedDegreeAlgebraicRelations :=
  modular_and_lie_package jetIndex_package c m G fl reducedPoly fb

end MixedShimura2.AnalyticUniformization
