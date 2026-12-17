/- Reading edition
Assembles the component lemmas into ineffective, explicit and computable bounds for
truncated radicals, S-unit splittings and values, S-adic root approximation and abc
exponents.
-/

import P.Roth.R.ReductionChainToMainBounds
import P.Roth.D.DepthTwoFactorAuxiliaryComponents
import P.Roth.C.CommonPrimePowerDividesLeading
import P.Roth.F.FactorSplittingProperties
import P.Roth.G.GroupedExponentBounds
import P.Roth.C.CoprimePartAndPrimePowerGroups
import P.Roth.P.PrimePowerGroupLogBound
import P.Roth.F.FactorThresholdInequality
import P.Roth.W.WittVariablePowerCoefficients
import P.Roth.B.BoundedGraphApproximation
import P.Roth.F.FrobeniusPowerFactorReduction
import P.Roth.W.WittFactorSystemMonomialReduction
import P.Roth.F.FrobeniusXYNonvanishing
import P.Roth.F.FactorAuxiliaryAssembly
import P.Roth.B.BinomialDepthTwoSqrtBound
import P.Roth.T.TiltedDepthTwoSqrtBound
import P.Roth.T.TiltedFactorParameterSelection
import P.Roth.T.TruncatedCountAssembly
import P.Roth.B.BalancedToGeneralTruncatedCount
import P.Roth.T.TruncatedCountReduction
import P.Roth.T.TruncatedBoundConsequence
import P.Roth.T.TruncatedBoundToRidout
import P.Roth.A.AbcFromTruncatedCubicForm
import P.Roth.C.CubicFormSquarefree
import P.Roth.E.ExplicitBoundsComputability
import P.Roth.R.RootApproxCertificateComponents
import P.Roth.W.WittRelationIdealVanishing
import P.Roth.F.FactorSystemEvalCompat
import P.Roth.D.DepthTwoFactorAuxiliaryConstruction
import P.Roth.D.DepthTwoParameterChoice
import P.Roth.P.PairedTruncatedBoundConsequences
import P.Roth.T.TiltedWittMonomialCounting
import P.Roth.S.SquarefreeReductionResultantBound
import P.Roth.W.WittLinearFactorization
import P.Roth.W.WittLinearFormProductIdealBound
import P.Roth.W.WittDifferentiationFiltrationBound
import P.Roth.F.FrobeniusDerivativeCertificate
import P.Roth.B.BinaryHomogeneousBezoutCertificates
import P.Roth.W.WeightedAuxiliaryPolynomialMain
import P.Arithmetic.E.ExistenceOfRuleSystemGradeExposure
import P.Arithmetic.I.IntegerVanishingReductionCompletion
import P.Arithmetic.E.EffectiveAbcFromExplicitVanishingBounds
import P.Roth.I.ImportedConstantComputable

namespace ArithmeticCore.Roth2

theorem root_approx_certificate_holds : RootApproxCertificate :=
  root_approx_certificate_of_components MonicPolynomialData.auxiliary_polynomial_exists2 MonicPolynomialData.divisible_expansion_direction_independent (MonicPolynomialData.exists_coprime_directional_pair MonicPolynomialData.weight_product_dvd_degree) MonicPolynomialData.certificate_weight_bound MonicPolynomialData.auxiliary_congruence_expansion MonicPolynomialData.witt_eval_const

theorem depth_two_factor_aux_exists : depthTwoFactorAuxExistence :=
  depth_two_factor_aux_of_components depth_two_parameter_choice depth_two_factor_aux_of_estimates (MonicPolynomialData.exists_bad_prime_discriminant_bound MonicPolynomialData.weight_product_dvd_degree) root_approx_certificate_holds bounded_graph_approximation frobenius_y_factor_reduction
    (factor_system_weight_reduction witt_variables_pow_mul_coeff) relation_ideal_vanishes factor_system_eval_compat grouped_exponent_bounds factor_splitting_properties prime_power_group_properties common_prime_power_divides_leading

theorem factor_aux_existence_simple_or_sqrt : factorAuxExistenceFor SimpleOrSqrtKappa :=
  tilted_factor_aux_of_estimates tilted_factor_parameter_selection depth_two_factor_aux_exists tilted_depth_two_sqrt_bound aux_dimension_of_tilted_bound factor_aux_assembly good_reduction_discriminant_exists witt_linear_factorization witt_linear_form_product_ideal_bound
    derivative_mem_wittIdeal_sub_weight bounded_frobenius_certificate binary_homogeneous_bezout witt_variables_pow_mul_coeff bounded_graph_approximation frobenius_y_factor_reduction (factor_system_weight_reduction witt_variables_pow_mul_coeff) frobenius_xy_nonvanishing

theorem prime_selection_to_truncated_count : primeSelectionToTruncatedCount :=
  truncated_count_of_factor_estimates truncated_count_assembly common_prime_power_divides_leading factor_splitting_properties grouped_exponent_bounds prime_power_group_properties prime_power_group_log_bound factor_threshold_inequality

theorem ineffective_main_bounds :
    (∃ C : ℕ → ℕ → ℕ → ℕ, TruncatedRadicalBoundFor SimpleOrSqrtKappa C ∧ SUnitSplitBoundFor SimpleOrSqrtKappa C ∧ SUnitValueBoundFor SimpleOrSqrtKappa C) ∧
      SAdicRootApproxBound ∧ AbcExponentBound :=
  main_bounds_of_reductions hRule ConstantTuple2.integer_vanishing_reduction factor_aux_existence_simple_or_sqrt prime_selection_to_truncated_count balanced_to_general_truncated_count truncated_count_bound_reduction truncated_bound_consequence truncated_bound_to_ridout
    (abc_exponent_from_truncated_bound cubic_xy_sum_squarefree)

theorem explicit_bounds_of_uniform_vanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) :
    TruncatedRadicalBoundFor SimpleOrSqrtKappa (truncatedCountHeightBound B) ∧ SUnitSplitBoundFor SimpleOrSqrtKappa (truncatedCountHeightBound B) ∧ SUnitValueBoundFor SimpleOrSqrtKappa (truncatedCountHeightBound B) ∧
      RidoutBoundWithConstant (ridoutHeightBound (truncatedCountHeightBound B)) ∧ AbcExponentBoundSeq (depthTwoHeightBound (truncatedCountHeightBound B)) :=
  explicit_simple_bounds_of_reductions hB factor_aux_existence_simple_or_sqrt prime_selection_to_truncated_count balanced_to_general_truncated_count truncated_count_bound_reduction truncated_bound_consequence truncated_bound_to_ridout
    (abc_exponent_from_truncated_bound cubic_xy_sum_squarefree)

theorem computable_bounds_of_uniform_vanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (hBComp : Computable B) : TruncatedRadicalComputableSimple ∧ SAdicRootApproxComputable :=
  computable_simple_bounds_of_reductions hB hBComp explicit_bounds_computable factor_aux_existence_simple_or_sqrt prime_selection_to_truncated_count balanced_to_general_truncated_count truncated_count_bound_reduction truncated_bound_consequence truncated_bound_to_ridout
    (abc_exponent_from_truncated_bound cubic_xy_sum_squarefree)

theorem explicit_bounds_imported_constant :
    TruncatedRadicalBoundFor SimpleOrSqrtKappa (truncatedCountHeightBound E.importedConstantZero) ∧ SUnitSplitBoundFor SimpleOrSqrtKappa (truncatedCountHeightBound E.importedConstantZero) ∧ SUnitValueBoundFor SimpleOrSqrtKappa (truncatedCountHeightBound E.importedConstantZero) ∧
      RidoutBoundWithConstant (ridoutHeightBound (truncatedCountHeightBound E.importedConstantZero)) ∧ AbcExponentBoundSeq (depthTwoHeightBound (truncatedCountHeightBound E.importedConstantZero)) :=
  explicit_bounds_of_uniform_vanishing uniform_integer_vanishing

theorem kappa_two_bounds_imported :
    KappaTwoRadicalBoundWith chernoffDimensionParameter (fun d t => truncatedCountHeightBound E.importedConstantZero (chernoffDimensionParameter d t) d (chernoffStepParameter t)) ∧
      KappaTwoSplitBoundWith chernoffDimensionParameter (fun d t => truncatedCountHeightBound E.importedConstantZero (chernoffDimensionParameter d t) d (chernoffStepParameter t)) :=
  kappa_two_bounds_of_reductions uniform_integer_vanishing factor_aux_existence_simple_or_sqrt prime_selection_to_truncated_count balanced_to_general_truncated_count truncated_count_bound_reduction truncated_bound_consequence truncated_bound_to_ridout
    (abc_exponent_from_truncated_bound cubic_xy_sum_squarefree) paired_truncated_bound_consequences

theorem computable_truncated_and_root_bounds : TruncatedRadicalComputableSimple ∧ SAdicRootApproxComputable := computable_bounds_of_uniform_vanishing uniform_integer_vanishing computable_imported_constant_zero

end ArithmeticCore.Roth2
