/- Reading edition
Instantiates several abstract statements, including lattice basis properties, a genus
lower bound from a power relation, a cubic genus upper bound, the pipeline hypotheses, and
the integral and Thue corollaries, by combining earlier results.
-/

module
public import P.Consequences.C.CorollaryPipelineAssembly
public import P.Consequences.T.TraceDualDifferentialCharacterization
public import P.Consequences.T.TwoChartIntegralBasisExistenceProof
public import P.Consequences.T.TwoChartRegularTraceDualBasis
public import P.Consequences.R.RegularDifferentialsFromTraceDuality
public import P.Consequences.R.RationalDistanceConjugatePairs
public import P.Consequences.B.BadPlaceMassHeightBound
public import P.Consequences.I.IntegerPolynomialToBivariate
public import P.Consequences.T.TraceDualPlaceRootCriterion
public import P.Consequences.C.CircleInversionCollinearOrCospherical
public import P.Consequences.C.ConjugateGraphCurveCounts
public import P.Consequences.C.ComplexConjugateEquationGeometry
public import P.Consequences.S.SquareValuePointsOnCurve
public import P.Consequences.B.BranchPlacesOfSquareRootCover
public import P.Consequences.S.ScaledQuadraticMonomialIntegrality
public import P.Consequences.Q.QuadraticExtensionMonomialSpan
public import P.Consequences.C.CrossRatioTransformInvariants
public import P.Consequences.C.CrossRatioHeightRecovery
public import P.Consequences.S.SmallHeightCrossRatioSelection
public import P.Consequences.G.GreedyAdmissibleConfigurations
public import P.Consequences.T.TraceMatrixDenominatorBound
public import P.Consequences.Q.QuadraticExtensionSpanAndIntegrality
public import P.Consequences.A.AuxiliaryPolynomialGridSpecialization
public import P.Consequences.R.ReducibleCurvePointBound
public import P.Consequences.B.BivariateFiberAndBadFiberCounts
public import P.Consequences.T.TranscendentalDifferentialSpans
public import P.Consequences.N.NoetherianInductionHeightBound
public import P.Consequences.Q.QuadraticAuxiliaryHeightEstimates
public import P.Consequences.G.GeneralPositionRationalDistanceBound
public import P.Consequences.T.TraceDualDegreeBoundsForDifferentials
public import P.Consequences.S.SimpleRootLiftingForPowerSeries
public import P.Consequences.B.BivariatePolynomialHeightBoundPart2
public import P.Consequences.Q.QuadraticDegreeFromRationalFixedField
public import P.Consequences.L.LaurentSeriesPullbackPlaces
public import P.Consequences.P.PointPlaceMassDecomposition
public import P.Consequences.C.ComplexRationalDistanceReduction
public import P.Consequences.C.ComplexToPlanarDistanceConcentration
public import P.Consequences.C.CollinearRationalDistanceNormalization
public import P.Consequences.F.FunctionFieldOfIrreducibleCurve
public import P.Consequences.C.CrossRatioNormalizationBound
public import P.Consequences.V.ValuationAtSpecializedCurveFactor
public import P.Consequences.Q.QuadraticGeneratorDiscriminantReduction
public import P.Consequences.I.ImaginaryQuadraticFieldConstruction
public import P.Consequences.Q.QuadraticFieldHeightCounting
public import P.Consequences.G.GenusLowerBoundAssembly
public import P.Consequences.Q.QuadraticTraceAuxiliaryForms
public import P.Consequences.C.ConjugateSquarePrimeHeightEstimate
public import P.Consequences.H.HouseAndDenominatorHeight
public import P.Consequences.L.LaurentExpansionAtSmoothPoints
public import P.Consequences.P.PowerSeriesSquareRootLifting
public import P.Consequences.B.BivariateSwapDegreeFacts
public import P.Consequences.R.RationalDistanceSetsInPlane

public section

namespace ArithmeticResults.HyperellipticHeights

open ArithmeticResults.Curves2 ArithmeticResults.ConjugateSquareBounds

theorem lattice_basis_properties : DifferentialBasisProperties := differential_basis_of_trace_duality IntegralBasisCharts.trace_dual_denominator_bounds

theorem two_le_genus_of_power_relation : GenusLowerBoundOfManyRamifiedFibers :=
  genus_lower_bound_assembly (integral_basis_to_regular_dual_basis IntegralBasisCharts.exists_two_chart_integral_basis IntegralBasisCharts.trace_dual_denominator_bounds) lattice_basis_properties
    trace_dual_denominator_bound eval_eq_zero_of_dual_place

theorem genus_le_four_cube_degree : DoubleCoverGenusBound :=
  quadratic_extension_reduction quadratic_extension_monomial_span scaled_monomial_integrality
    (trace_dual_bound_assembly IntegralBasisCharts.trace_dual_denominator_bounds surjective_smul_differential)

theorem pipeline_hypotheses_hold : CorollaryPipeline where
  patchState := quadratic_sample_bound_of_auxiliary
    (quadratic_auxiliary_forms_of_trace house_and_denominator_le_height ht_aeval_bivariate_le)
    conjugate_square_prime_height_bound exists_triple_cross_ratio_height_le (quadratic_discriminant_of_house_bound house_and_denominator_le_height)
  frameNormalizedBound := frame_normalized_bound height_le_cross_ratio_height cross_ratio_transform_properties
    (quadratic_height_count_bound house_and_denominator_le_height)
  square_point_bound n d U h := square_point_bound_assembly fiber_counts_of_irreducible n d U
    (square_value_points_bound exists_function_field_point (laurent_embedding_at_smooth_point power_series_simple_root_lift)
      (quadratic_lift_of_simple_root_lift power_series_simple_root_lift) laurent_place_properties quadratic_extension_monomial_span
      (genus_bound_from_branch_places quadratic_extension_monomial_span exists_valuation_at_specialized_factor two_le_genus_of_power_relation) genus_le_four_cube_degree
      n d U h)
  cluster := conjugate_graph_point_bound cross_ratio_transform_properties bidegree_swap_properties exists_bivariate_of_int_poly
    (curve_points_bound_reducible bidegree_swap_properties)
  stepUp B h := inversion_collinear_bound_succ (B + 1)
    (collinear_bound_of_normalized_bound B (rational_distance_bound_of_sextic_bound B h))
  toRationalDistanceStructure B N h h' := planar_concentration_of_complex _
    (complex_concentration_reduction rational_distance_set_scaled exists_imaginary_quadratic_field
      finrank_two_of_rational_fixed_field conjugate_equation_line_or_sphere B N h h')
  toGeneralPositionBound := general_position_of_concentration

theorem integral_and_thue_corollaries : ConjugateSquareBounds.IntegralAndThueCorollaries :=
  pipeline_hypotheses_hold.integral_thue_of_pipeline noetherian_height_bound
    (auxiliary_bounds_of_grid_specialization bad_mass_and_height_bounds bad_places_mass_le_height)

end ArithmeticResults.HyperellipticHeights
