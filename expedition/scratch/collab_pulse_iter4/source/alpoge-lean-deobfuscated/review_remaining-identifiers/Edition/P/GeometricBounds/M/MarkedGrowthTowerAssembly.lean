/- Reading edition
Combines the curve inputs, word monodromy results and intermediate marked model estimates
to derive tower existence from marked model growth.
-/

import P.GeometricBounds.W.WordMonodromyAssembly
import P.GeometricBounds.L.LocalTransportAndPeriodicMonodromy
import P.GeometricBounds.P.PermutationInversionAutomorphismLifts
import P.GeometricBounds.M.MonicPolynomialRootsAndCoefficients
import P.GeometricBounds.S.SortedRootChartMonodromy
import P.GeometricBounds.M.MonodromyFixesProductsAcrossCuts
import P.GeometricBounds.M.MonodromyOfSeparatedColumnRotations
import P.GeometricBounds.P.PuiseuxParametrizationFromRootFacts
import P.GeometricBounds.A.AnalyticRootMonodromyDecomposition
import P.GeometricBounds.R.RootParametrizationAtLargeParameters
import P.GeometricBounds.C.CoveringByRootsOfSeparableFibers
import P.GeometricBounds.F.FrameFromLargeRootUniformization
import P.GeometricBounds.F.FrameTransportAcrossHorizontalSegments
import P.GeometricBounds.L.LocalBranchesAsFramePermutationCycles
import P.GeometricBounds.E.ExtendingInvariantLabelsAcrossStrips
import P.GeometricBounds.W.WeightedScalingOfPolynomialSystems
import P.GeometricBounds.P.PrincipalCoverLiftMonodromyLaws
import P.GeometricBounds.P.PullbackOfPrincipalCoverTowers
import P.GeometricBounds.F.FrameMonodromyEdgeLabeling
import P.GeometricBounds.S.SplitColumnsAndLocalBranchCounts
import P.GeometricBounds.G.GramInterpolationEstimates
import P.GeometricBounds.S.SeparatedColumnCriterionFromFrameData
import P.GeometricBounds.F.FamilyEdgesFromSeparatedColumns
import P.GeometricBounds.P.PuncturedDiskLiftExistence
import P.GeometricBounds.P.PuncturedPlaneLiftExistence
import P.GeometricBounds.E.EndpointLiftContinuity
import P.GeometricBounds.C.CountingBranchesByPuncturedDiscCharts
import P.GeometricBounds.C.CombinedMarkedPolynomialProperties
import P.GeometricBounds.W.WeightedScalingOfMarkedPlaneCurves
import P.GeometricBounds.R.RightLimitSheetUniquenessAndStability
import P.GeometricBounds.C.ConstructingMarkedBranchData
import P.GeometricBounds.M.MarkedBranchTransportAndErasure
import P.GeometricBounds.M.MarkedBranchTransportCompatibility
import P.GeometricBounds.L.LocalMarkedMonodromyTower
import P.GeometricBounds.R.RootStripDecomposition
import P.GeometricBounds.C.ColumnProductMonodromyInvariance
import P.GeometricBounds.C.ColumnAssignmentExistenceAndUniqueness
import P.GeometricBounds.C.ColumnMonodromySeparationForMarkedPoints
import P.GeometricBounds.S.SheetStabilityNearSeparableStrips
import P.GeometricBounds.C.ColumnMatchingFromStripData
import P.GeometricBounds.T.TransitivityPassesToSubCover
import P.GeometricBounds.L.LocalMonodromyAssembly
import P.GeometricBounds.M.MonodromyHomotopyTransferInputs
import P.GeometricBounds.S.ScaledCircleMonodromyShift
import P.GeometricBounds.N.NontrivialDegenerationMonodromy
import P.GeometricBounds.V.VanishingExponentOfSmallLoopLifts
import P.GeometricBounds.T.TowerExistenceFromMarkedModelGrowth

namespace ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding

theorem marked_monodromy_steps : MarkedMonodromySteps where
  hCurveBase := combined_polynomial_properties
  hCurveAux2 := marked_scaling_properties
  hCurveInput3 := right_limit_sheet_stability
  hCombinedInput6 := marked_branch_data_exists
  hBaseStep4 := marked_branch_transport_properties
  hInputStep := marked_branch_compatibility
  hCombinedStep2 := local_monodromy_tower_exists
  hCurveEstimate := root_strip_decomposition_holds
  hFixed34 := column_product_monodromy_invariance
  hCurveData3 := column_assignment_exists_holds
  hDataStep := column_point_separation_holds
  hInputConsequence := sheet_stability_holds
  hDataConclusion := column_matching_holds
  hBaseData7 := cover_transitivity_holds
  hStepEstimate4 := local_monodromy_assembly_holds
  hEstimateConsequence2 := monodromy_homotopy_transfer_holds
  hFixedEstimate := scaled_circle_monodromy_shift
  curveBound := degeneration_nontrivial_monodromy
  hCombinedEstimate5 := cusp_exponent_vanishes_holds
  marked_model_growth_to_tower := tower_exists_of_marked_growth

theorem cell_decomposition_inputs_assembled : CellDecompositionInputs := by
  have monodromy_package_assembled := WordMonodromy.monodromy_package_assembled
  have hOrderInput2 := Order.word_order_and_analytic_steps.hOrderInput2
  have hOrderBase2 := Order.word_order_and_analytic_steps.hOrderBase2
  have hOrderStep := Order.word_order_and_analytic_steps.hOrderStep
  have hMonodromy := RootMonodromy.transport_monodromy_of_local_cover hOrderInput2
  have exists_theta_uniformization2 := RootMonodromy.good_approx_of_pair_gadget_and_independence hOrderBase2 hOrderStep
  have hMonicRootFacts := RootMonodromy.monic_polynomial_root_facts
  have hCellSplit := RootMonodromy.root_chart_exists_holds exists_theta_uniformization2 hMonicRootFacts
  have hCutProductInvariance := RootMonodromy.monodromy_fixes_cut_products
  have hCellInput := RootMonodromy.color_twist_of_column_rotations
  have hCellsAux := RootMonodromy.puiseux_of_monic_root_facts hMonicRootFacts
  have nested := RootMonodromy.monodromy_of_analytic_roots hMonodromy hMonicRootFacts hCutProductInvariance hCellInput
  have infinity := RootMonodromy.large_roots_of_monic_root_facts hMonicRootFacts
  have hFiberRootCover := RootMonodromy.fiber_root_properties_of_large_roots hMonicRootFacts infinity
  have hNonemptyFrame := RootMonodromy.nonempty_frame2 infinity hFiberRootCover
  have hInfinityStep := RootMonodromy.frame_transport_laws_of_root_cover hFiberRootCover
  have hInfinityComparison := RootMonodromy.frame_local_cycles_of_transport_laws hFiberRootCover hInfinityStep
  have hInfinitySep := RootMonodromy.extend_frame_invariant_labels hFiberRootCover hInfinityStep
  have hCellsBound := RootMonodromy.scale_props_of_cells hMonicRootFacts
  have hDescent := RootMonodromy.principal_cover_lift_monodromy_laws
  have hDescentAux := RootMonodromy.tower_pullback_property
  have hAssembly := RootMonodromy.edge_labeling_of_local_cycles monodromy_package_assembled hFiberRootCover hInfinityStep hInfinityComparison
  have hAssemblyCells := RootMonodromy.column_decomposition_of_split_data monodromy_package_assembled hMonicRootFacts hFiberRootCover hInfinityStep hInfinityComparison
  have hSeparationAux := RootMonodromy.estimates_of_covering hFiberRootCover
  have separated := RootMonodromy.separated_columns_of_frame_data monodromy_package_assembled hMonicRootFacts hFiberRootCover hInfinityStep hInfinityComparison hInfinitySep hSeparationAux
  have hSeparated := RootMonodromy.family_edges_of_separated_columns monodromy_package_assembled hAssemblyCells separated
  have levelData3 := OrderedLevels.lift_of_trivial_monodromy
  have hOrderedStep := OrderedLevels.punctured_plane_lift hOrderInput2 levelData3
  have hOrderedFinal := OrderedLevels.lift_endpoint_continuous
  exact ⟨monodromy_package_assembled, hOrderInput2, hMonodromy, hMonicRootFacts, hCellSplit, hCutProductInvariance, hCellInput, hCellsAux, nested, hFiberRootCover,
    hNonemptyFrame, hInfinityStep, hCellsBound, hDescent, hDescentAux, hAssembly, hAssemblyCells, hSeparated, hOrderedStep, hOrderedFinal⟩

theorem pointwise_consequence_of_curve_inputs (boxEstimates : BoxEstimates) : BranchCountFromCuspCharts := RootMonodromy.branch_count_of_local_parametrizations boxEstimates cell_decomposition_inputs_assembled.hCellsAtInfinity

theorem marked_model_growth_to_tower : MarkedModelGrowthToTower := marked_monodromy_steps.top cell_decomposition_inputs_assembled WordMonodromy.word_monodromy_properties

end ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
