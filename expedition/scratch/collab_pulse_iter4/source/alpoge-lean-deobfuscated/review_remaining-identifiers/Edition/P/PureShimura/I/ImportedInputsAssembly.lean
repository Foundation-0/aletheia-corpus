/- Reading edition
Packages the imported analytic, arithmetic, and o-minimal inputs into one structure and
derives each intermediate statement by composing the corresponding imported lemmas.
-/

import P.PureShimura.H.HolomorphyPullbackAndModelFormula
import P.PureShimura.A.AutomorphismComponentClosedness
import P.PureShimura.C.ConjugacyOfScalarExtendedEmbeddings
import P.PureShimura.P.PlaneNormsAndCayleyDistances
import P.PureShimura.T.ThetaBaseShiftedBlockEquivariance
import P.PureShimura.L.LatticePointPackingBound
import P.PureShimura.S.SeparatedPointKernelSumBound
import P.PureShimura.H.HolomorphicMatrixEntriesAndChartVolume
import P.PureShimura.P.PoincareSeriesPeakFunctions
import P.PureShimura.B.BoundedIntegralKernelBasis
import P.PureShimura.I.IntegerRelationLogGapApproximation
import P.PureShimura.P.PeriodicHolomorphicDecayBound
import P.PureShimura.G.GramDeterminantAdmissibility
import P.PureShimura.S.SuccessiveMinimaReductionTheory
import P.PureShimura.N.NearbyMaximumComparisonPrinciple
import P.PureShimura.C.ComponentGroupInvariantMeasure
import P.PureShimura.S.SymmetricSpaceKernelIntegralBounds
import P.PureShimura.R.RootOfUnityInterpolationApprox
import P.PureShimura.R.RationalMatrixCastsAndReductionCounting
import P.PureShimura.B.BoundedKernelBasesForReducedPoints
import P.PureShimura.A.AutomorphismsFixingCellAssignments
import P.PureShimura.W.WeightedGramBoundsAndCellCovers
import P.PureShimura.S.ShortLatticeBasesForSubspaces
import P.PureShimura.C.CountingNilpotentDisplacements
import P.PureShimura.S.ScaledTraceProjectionAssembly
import P.PureShimura.U.UpperHalfPlaneBoundsForForms
import P.PureShimura.C.ChartBoundednessOfModularForms
import P.PureShimura.R.RealStructureAndFrameworkMembership
import P.PureShimura.B.BoundedGeneratorsViaLevelSeparation
import P.PureShimura.C.ContractionFromAdmissibility
import P.PureShimura.G.GenericPairTransportAssembly
import P.PureShimura.R.ReductionSectionIntertwining
import P.PureShimura.H.HolomorphicTwoRadiusBound
import P.PureShimura.B.BergmanProjectionAndHaarMeasure
import P.PureShimura.A.AutomorphyCocycleMeasurableSelection
import P.PureShimura.C.ClosedSubmonoidsContainingExponentials
import P.PureShimura.P.PadicResidueApproximation
import P.PureShimura.S.SeparatingFormsAndNonvanishingNeighborhoods
import P.PureShimura.T.ThreeBallSmallnessAndMultipliers

set_option autoImplicit false
namespace PureShimura2.ModelValuationsAndHeights.everyAtom
open SubdataAndModularForms

structure Package : Prop where
  cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance
  height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology
  hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound
  intCast_mulVec_eq : EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.FiniteMonomialChartCover
  overflow_le_bucket_capacity : F.SpecialLieStructure
  gatherAt : Siegel2.AdaptedPolynomialBasis
  routing_lower_bound : Siegel2.GramDeterminantBounds
  isBounded_iff2 : FiniteGrowthAlgebra.invariantSubspaceClosed
  approximate_nilpotent_ad_exp : PureShimura2.E.ArithmeticElementsLiftToSiegel
variable (o : Package)
include o
theorem translateWitt : HasPairedFlagTransfer := A.translateWitt o.cn o.height_bound_of_offdiag
theorem tensor2 : ModelDimensionFormula := A.model_dimension_formula o.cn o.height_bound_of_offdiag
theorem numerical_bounds : NumericalBounds := GrowthHypothesis.discriminant_estimates_le_bound (tensor2 o)
theorem localCharts_of_scaled_bounds : RankStatement := GrowthHypothesis.localCharts_of_scaled_bounds (tensor2 o)
theorem coordinateTail : uniformAuxiliaryChartBounds := kernel_sum_assembly (tensor2 o) (numerical_bounds o) lattice_packing_bound2
theorem twisted_norm_sub_bounds : W.LipschitzNormBound := chartVolumeAssembly_holds (tensor2 o) (numerical_bounds o) (localCharts_of_scaled_bounds o)
theorem height_tower_cover_holds : cellCoverExists := U.height_tower_cover_holds o.gatherAt o.routing_lower_bound log_gap_approximation
theorem torsion_coset_definable_holds : nearbyBoundedFixedPoint := U.torsion_coset_definable_holds (height_tower_cover_holds o)
theorem exists_scaled_trace_projection : boundedQuotientFamily := SubdataAndModularForms.H.exists_scaled_trace_projection (height_tower_cover_holds o) U.cell_eigenspace_bounds periodic_decay_bound
theorem boundedCoannihilator : QuotientGrowthBound := SubdataAndModularForms.H.boundedCoannihilator o.height_bound_of_offdiag o.hFinMod o.intCast_mulVec_eq (numerical_bounds o)
theorem reduction_framework_holds : ModularFunctionBounds.BoundedCenterConfiguration := ModularFunctionBounds.GaloisTransferData.reduction_framework_holds (numerical_bounds o) BinaryField.exists_level_separating_family
theorem auxNode : W.IsGenericPair := SubdataAndModularForms.E.auxNode (translateWitt o) (tensor2 o) A.fourPermutations (numerical_bounds o) (localCharts_of_scaled_bounds o) (reduction_minima_of_basis o.gatherAt o.routing_lower_bound) (SubdataAndModularForms.E.center2 A.fourPermutations admissibility_along_disc2) BinaryField.exists_level_separating_family
theorem local_maximum_transfer_holds : ModularFunctionBounds.pointNormComparison := ModularFunctionBounds.maxComparison_of_inputs (translateWitt o) (tensor2 o) A.block_reduction (auxNode o) (reduction_framework_holds o) ModularFunctionBounds.GaloisTransferData.hEqOn
theorem uniform_approximation_bound_holds : W.UniformApproximationBound2 := HolomorphicDomainCharts.uniform_approximation_bound o.cn (translateWitt o) (tensor2 o) A.fourPermutations (numerical_bounds o) (localCharts_of_scaled_bounds o) separately_near_holo_approx
  (HolomorphicDomainCharts.proj o.cn o.height_bound_of_offdiag (translateWitt o) (tensor2 o) A.fourPermutations (numerical_bounds o) (localCharts_of_scaled_bounds o) invariant_measure_exists_of_closed (kernel_integral_assembly_holds (tensor2 o) A.fourPermutations (numerical_bounds o) lattice_packing_bound2))
variable (hFrame25 : boundedBasisAndDisplacement)
include hFrame25
theorem selectByKeyOrder : LocalApproximation := peak_function_assembly_holds o.cn o.height_bound_of_offdiag (tensor2 o) (numerical_bounds o) (coordinateTail o) hFrame25
theorem orbit_cover : pairReduction := M.orbit_cover (tensor2 o) A.fourPermutations (numerical_bounds o) hFrame25 (WellFormed.inner_frame_apply_eq_matrix_sum A.fourPermutations).1 (translateWitt o) A.block_reduction o.gatherAt o.routing_lower_bound (M.derivation_kernel_of_local_constancy A.fourPermutations o.isBounded_iff2) o.approximate_nilpotent_ad_exp (U.uniform_bound_implication (height_tower_cover_holds o))
omit o in
theorem rational_point_approximation_holds : fixedPointRationalApprox := U.rational_point_approximation_holds hFrame25 bounded_integral_kernel2 GrowthHypothesis.hPrimeCase
theorem bounded_from_nonvanishing : vanishingAtSmallPointsCriterion := ModularFunctionBounds.V.bounded_holds o.cn o.overflow_le_bucket_capacity (tensor2 o) (numerical_bounds o) (torsion_coset_definable_holds o) (U.left_independent_input_proof hFrame25) (exists_scaled_trace_projection o) (twisted_norm_sub_bounds o) (selectByKeyOrder o hFrame25) (rational_point_approximation_holds hFrame25)
theorem growthBound_scale : boundedPointVanishingCriterion := ModularFunctionBounds.V.point_vanishing_criterion_holds o.cn o.overflow_le_bucket_capacity (tensor2 o) (numerical_bounds o) (torsion_coset_definable_holds o) (U.left_independent_input_proof hFrame25) (exists_scaled_trace_projection o) (twisted_norm_sub_bounds o) (selectByKeyOrder o hFrame25) A.fourPermutations (orbit_cover o hFrame25) (rational_point_approximation_holds hFrame25) (reduction_framework_holds o)
theorem approximation_from_nonvanishing : ModularFunctionBounds.nonvanishingAtTranslate := ModularFunctionBounds.V.approximation_holds o.cn o.overflow_le_bucket_capacity (tensor2 o) (numerical_bounds o) (torsion_coset_definable_holds o) (U.left_independent_input_proof hFrame25) (exists_scaled_trace_projection o) (twisted_norm_sub_bounds o) (selectByKeyOrder o hFrame25) A.fourPermutations (orbit_cover o hFrame25)
theorem low : ModularFunctionBounds.LargeWeightMultiplierExists := ModularFunctionBounds.V.hEquivEstimate o.cn (tensor2 o) (numerical_bounds o) (localCharts_of_scaled_bounds o) ModularFunctionBounds.degree_blockSum_ge (torsion_coset_definable_holds o) (U.left_independent_input_proof hFrame25) (exists_scaled_trace_projection o) (twisted_norm_sub_bounds o) (selectByKeyOrder o hFrame25) (local_maximum_transfer_holds o) (reduction_framework_holds o)

end PureShimura2.ModelValuationsAndHeights.everyAtom
