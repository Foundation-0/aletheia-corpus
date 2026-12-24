/- Reading edition
Instantiates the quantitative atlas assembly theorem with the established counting
prerequisites and the local, algebraic, and arithmetic ingredient bundles.
-/

import P.Vojta.C.CountingPrerequisitesConstructionPart3
import P.Vojta.R.RationalPadicLogTangentMatrices
import P.Vojta.V.ValuationAdaptedLogJacobianMinor
import P.Vojta.P.ProjectiveLevelTransfer
import P.Vojta.M.MaximalMinorDeterminantBound
import P.Vojta.B.BilinearPairingDeterminantBounds
import P.Vojta.S.SupportDichotomyFromGapBounds
import P.Vojta.R.RationalPlaceHeightTransfer
import P.Vojta.E.ExceptionalPrimeLogWeightBound
import P.Vojta.E.EtaleSizeBoundsByGenericElimination
import P.Vojta.S.SizedRelationsUnderEvaluationAndDescentPart2
import P.Vojta.G.GermWeightPropertiesFromBoundsPart2
import P.Vojta.G.GermWeightedAlgebraClosurePart2
import P.Vojta.N.NormalizedLogarithmicDerivationFramePart2
import P.Vojta.T.TranscendenceBoundsFromDerivationsPart2
import P.Vojta.I.IntegralRelationSizeBounds
import P.Vojta.S.SpecializedPolynomialRootEstimates
import P.Vojta.I.ImplicitPolynomialGermExtensionPart2
import P.Vojta.R.RationalExtensionByDescent
import P.Vojta.W.WeightedSimplexExtensionAndRationalGerm
import P.Vojta.D.DifferentialDependenceInputAssemblyPart2
import P.Vojta.C.ControlledApproximationClosureLaws
import P.Vojta.R.RootProductDifferentialCongruence
import P.Vojta.R.ResidueCharacterSumValuation
import P.Vojta.C.ControlledRootDifferencesValuation
import P.Vojta.S.SubsetProductCongruenceWitness
import P.Vojta.S.SmallHittingSetForDenseFamilies
import P.Vojta.S.SeparatingFamiliesOfSubsetProducts
import P.Vojta.C.CountingAdmissibleExponentVectors
import P.Vojta.D.DualNumberPointSeparation
import P.Vojta.V.ValuationResidueMonoidRepresentation
import P.Vojta.H.HasseResultantCoefficientBounds
import P.Vojta.M.MonomialTestExponentControl
import P.Vojta.R.RootSeparationValuationLemmas
import P.Vojta.D.DerivationConstantPolynomialVanishing
import P.Vojta.D.DerivationRootApproximation
import P.Vojta.D.DerivationCorrectionLift
import P.Vojta.Q.QAdicCharacterConstruction
import P.Vojta.G.GermLiftingHypothesesAssemblyPart2
import P.Vojta.W.WittSubstitutionFactorization
import P.Vojta.M.MaximalMinorHeightToPairBounds
import P.Vojta.I.IteratedDerivationWeightBounds
import P.Vojta.G.GermLiftingByBoundedCombinations
import P.Vojta.I.IteratedDerivativePlaceBound
import P.Vojta.F.FilteredRationalBasisHeightEstimate
import P.Vojta.C.CommutingDerivativeSpanHeight
import P.Vojta.D.DualReductionByMinorRatios
import P.Vojta.F.FirstIntegralRelationFromDerivativeSpans
import P.Vojta.D.DerivationIndependenceAndMonomialBounds
import P.Vojta.D.DerivationLiftsAcrossGermExtensions
import P.Vojta.G.GermBracketPairingReduction
import P.Vojta.R.RationalPlaceNormCriteria
import P.Vojta.B.BracketPairingVolumeEstimate
import P.Vojta.L.LogDerivativePairingSpecialization
import P.Vojta.V.VolumeExcessRecursiveStepAssembly
import P.Vojta.R.RecursiveGrowthBoundProperties
import P.Vojta.C.ConstantRowIndependenceBounds
import P.Vojta.V.VolumeExcessRankInductionPart2
import P.Vojta.E.EndpointCutWeightGrowthAssembly

namespace ArithmeticCore.V.AtlasAssembly

theorem jump_iterate_property : QuantitativeInputs :=
  assemble_quantitative_inputs counting_prerequisites
    ⟨rational_log_tangent_matrix_bounds, exists_valuation_adapted_log_jacobian, projective_level_transfer_facts,
        determinant_bound_assembly, assemble_pairing_determinant_bound, support_dichotomy_from_gap_bounds,
        rational_height_transfer, exceptional_prime_log_weight_bound⟩
    ⟨etale_size_bound_of_elimination, assemble_sized_relation_bounds, germ_weight_properties_of_bounds,
        germ_regularity_assembly, normalized_log_frame_assembly, transcendence_bound_of_lift, integral_relation_reduction,
      specialized_root_bound_of_relation, implicit_germ_extension_assembly, rational_extension_by_descent,
          simplex_extension_and_rational_germ, assemble_differential_dependence_step⟩
    ⟨controlled_approx_closure_laws, root_product_differential_congruence, residue_sum_assembly,
        root_differences_controlled, subset_product_congruence_witness, exists_small_hitting_set,
        subset_product_separation_of_cover,
      exists_bounded_exponent_family, dual_number_point_separation, valuation_residue_representation,
          hasse_resultant_properties, test_exponents_detect_control, root_separation_statement,
          polynomial_vanishing_of_independent_derivs,
      root_separation_assembly, derivation_lift_assembly, nonarchValuationChar, assemble_germ_lifting_criterion⟩
    ⟨witt_substitution_factorization, height_to_pair_bound_step2, iterated_derivation_weight_bound,
        assemble_germ_lift_step, iterated_derivative_bound_assembly,
      assemble_filtered_basis_height, derivative_span_height_assembly, assemble_dual_reduction2,
          assemble_first_integral_relation, assemble_derivation_reduction⟩
    ⟨assemble_derivation_lift_extension, assemble_germ_bracket_reduction, rational_places_assembly,
        assemble_bracket_volume_estimate, log_pairing_specialization_assembly, assemble_volume_excess_recursion,
      growth_properties_hold2, constant_row_independence_bound, assemble_volume_excess_induction, growth_bound_assembly⟩

end ArithmeticCore.V.AtlasAssembly
