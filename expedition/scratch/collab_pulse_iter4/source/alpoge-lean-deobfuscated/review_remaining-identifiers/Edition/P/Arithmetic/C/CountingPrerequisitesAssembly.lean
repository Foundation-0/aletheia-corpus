/- Reading edition
Assembles the counting prerequisites for height bounds from duality, extension, expansion
and other previously established results.
-/

module
public import P.Vojta.A.ArithmeticBoundsGrowthAssembly
public import P.Vojta.A.AssembledLogJacobianBounds
public import P.Vojta.D.DualDerivationsForTranscendenceBases
public import P.Vojta.D.DerivationsDeterminedByTranscendenceBases
public import P.Vojta.D.DerivationExpansionFromUniqueness
public import P.Vojta.R.RationalFinitePlacesAndPadicNorms
public import P.Vojta.R.RationalPlacesProductFormulaFacts
public import P.Vojta.S.SymplecticDecompositionOfDerivations
public import P.Vojta.A.AdelicShortVectorDichotomyProof
public import P.Vojta.I.IntegerBasisFromDualLowerBound
public import P.Vojta.L.LocallyIntegralBasisForPrimeMatrices
public import P.Vojta.W.WronskianFromConstantIndependence
public import P.Vojta.S.SimpleRootLogDerivativeEstimate
public import P.Vojta.S.SeparatedRootCoefficientEstimates
public import P.Vojta.C.CriticalPointAtNearestRootDistance
public import P.Vojta.D.DerivationLiftToAlgebraicClosure
public import P.Vojta.F.FinitePlaceRamificationAndDiscriminants
public import P.Vojta.N.NonarchimedeanRankOneDeterminants
public import P.Vojta.G.GlobalComparisonOfPlaceLogSums
public import P.Vojta.P.PlaceLogSumHeightMajorant
public import P.Vojta.S.SummingLocalChartHeightBounds
public import P.Vojta.T.TruncatedCountFinitePlaceFormula
public import P.Vojta.R.RegularityViaAugmentedJacobian
public import P.Vojta.T.TangentBasisFromGeneratingCoordinates

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.stages2 ArithmeticCore.V.AbcCriteria.Assumptions2 ArithmeticCore.V.TensorValuationExtension

theorem counting_prerequisites : ArithmeticCore.V.Main7.CountingPrerequisites where
  dual := LogJacobianBounds.finite_dual_derivations_exist
  hDualDerivations := LogJacobianBounds.dual_derivations_exist
  ext := LogJacobianBounds.derivation_eq_zero_of_basis
  expansion := (derivation_consequences_of_uniqueness LogJacobianBounds.derivation_eq_zero_of_basis).1
  selectedPrime2 := (derivation_consequences_of_uniqueness LogJacobianBounds.derivation_eq_zero_of_basis).2
  primeDivisors := rational_finite_place_prime_equivalence
  slot_optional_label_card_le := place_properties
  bracket := bracket_pairing_identity
  jacobianMatrix := symplectic_decomposition_holds bracket_pairing_identity
  short := short_vector_dichotomy_holds dual_lower_bound_basis_holds local_integral_basis_holds
  wronskian := Main9.wronskian_criterion
  simple := simple_root_log_derivative_bound
  separatedRootCoeffBound := separated_root_coeff_bound
  nearestRootCriticalPoint := nearest_root_critical_point
  closure := derivation_lift_to_algebraic_closure
  above := Compatibility.finite_place_ramification_discriminant_bounds
  rankOne := Compatibility.nonarchimedean_det_rank_one_update_bound
  compare := SmallHeight.place_log_sum_comparison
  le := SmallHeight.place_log_sum_le_sum_heights
  sum := importedCharts.height_bound_from_local_estimates
  count := importedCharts.trunc_count_properties
  etale := regularity_of_specialisation
  tangent := tangent_basis_of_dual_derivations LogJacobianBounds.finite_dual_derivations_exist LogJacobianBounds.derivation_eq_zero_of_basis

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly
