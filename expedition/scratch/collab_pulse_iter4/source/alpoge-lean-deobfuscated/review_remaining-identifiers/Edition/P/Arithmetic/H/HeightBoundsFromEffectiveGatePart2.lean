/- Reading edition
Packages rational extension and rational place results into two prerequisite structures
and combines them with an effective hypothesis to establish height bounds.
-/

import P.Vojta.A.AckermannArithmeticHeightThreshold
import P.Arithmetic.E.EffectiveAbcFromExplicitVanishingBounds
import P.Arithmetic.N.NumberFieldVanishingReductionAssembly
import P.Vojta.I.ImportedBaseBoundGrowth
import P.Arithmetic.C.CountingPrerequisitesAssembly
import P.Vojta.A.AdmissibleSpecializationGrowthTransfer
import P.Vojta.R.ResidueHeightBoundsFromBoxEstimates
import P.Vojta.V.VolumeExcessRankInduction
import P.Vojta.C.CoordinateRowBoundsFromVolumeInductionPart2
import P.Vojta.U.UniformGrowthForCoordinateRowBounds
import P.Vojta.F.FourfoldGrowthLiftInputAssembly
import P.Vojta.R.RationalExtensionPrinciplesPart2
import P.Vojta.H.HeightTransferStatementBundlePart2
import P.Arithmetic.A.AuxiliaryParameterEstimateAssemblyPart3
import P.Vojta.C.ChartSolutionStatementBundle
import P.Vojta.C.ChartSolutionHeightImplications

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly
open ArithmeticCore.V.Main7

theorem rational_extension_prerequisites : LocalEstimatePrerequisites where
  mono := specialization_growth_transfer
  values := place_properties_of_box_estimates
  lift := SubstMap.regular_system_lift_holds
  cut := SubstMap.regular_system_variable_elimination
  chart2 := SubstMap.pair_extension_of_regular_lift
  next := SubstMap.pair_reduction_of_variable_elimination
  kernel := SubstMap.bounded_kernel_vector_of_quotient_height
  relative := SubstMap.coordinate_relation_of_kernel_bound
  push := SubstMap.relation_transfer_of_coordinate_bound
  alg_of_size_finite_card_le2 := HeightTransfer2.alg_of_size_count_of_lift
  root := HeightTransfer2.heightTransfer_holds
  minpoly := HeightTransfer2.minpoly_size_of_box_estimates
  logDeriv6 := HeightTransfer2.algebraic_derivative_growth_reduction
  factor := HeightTransfer2.bounded_factorization_of_root_bound
  simple := HeightTransfer2.root_size_statement_holds
  extend := HeightTransfer2.transfer_statement_holds
  transfer := HeightTransfer2.valuation_to_absolute_value_reduction
  hWeightRelation2 := HeightTransfer2.exists_maximizing_tuple
  primal := HeightTransfer2.frame_statement_holds
  expansion := HeightTransfer2.combined_statement_holds
  pivot := stages2.IsChartSolution.pivot_normalization
  bounds2 := stages2.IsChartSolution.determinant_bounds
  productFormula := stages2.IsChartSolution.product_formula_sum
  bridge := stages2.IsChartSolution.bounded_derivation_facts
  limitData := stages2.IsChartSolution.local_volume_facts
  symmetricTowerExcess := stages2.IsChartSolution.volume_transfer
  jacobianMatrix := stages2.IsChartSolution.bracket_basis_existence
  auxiliary_structure_of_components := stages2.IsChartSolution.contact_approximation_reduction_holds
  level := stages2.IsChartSolution.represents_few_optimal
  dichotomy := stages2.IsChartSolution.small_combination_or_row_transform_holds
  commuting := Main9.IsChartSolution.lift_of_expansion_and_residues
  wronskian := Main9.IsChartSolution.auxiliary_implication
  cmFieldPropertiesProof := Main9.IsChartSolution.unit_step_chart_condition
  support6 := Main9.IsChartSolution.lift_of_expansion_and_step_condition
  degree := Main9.IsChartSolution.lift_chart_condition
  siegelProof := Main9.IsChartSolution.lift_residue_condition
  edges2 := Main9.IsChartSolution.lift_of_rational_place_bounds
  unitEdge := Main9.IsChartSolution.place_bound_of_volume_limit
  leading := Main9.IsChartSolution.val_iterated_derivation_expansion
  order := Main9.IsChartSolution.lift_of_iterated_derivation_expansion
  preliminary_hypotheses := Main9.IsChartSolution.combine_unit_step_conditions
  hDualDerivations := Main9.IsChartSolution.lift_of_basis_and_expansion
  split := Main9.IsChartSolution.lift_of_derivation_expansion
  gate := Main9.IsChartSolution.compatibility_of_dual_and_embedding
  quotient := Main9.IsChartSolution.combine_lifted_derivation_conditions
  space := Main9.IsChartSolution.global_height_bound_reduction_holds
  expTower := Compatibility.compatibility_statement_holds
  residue2 := Compatibility.size_comparison_of_derivation_extension
  sum := Compatibility.place_log_bound_of_kernel_expansions

theorem rational_place_prerequisites : GlobalReductionPrerequisites where
  level := SubstMap.extension_or_reduction_assembly
  adjoin := SubstMap.rationalExtensionByDescent_holds
  places := stages2.IsChartSolution.derivation_frame_extension_reduction_holds
  height := stages2.IsChartSolution.height_combination
  mono := stages2.IsChartSolution.volume_excess_subset
  step := stages2.IsChartSolution.volume_excess_rank_reduction
  symmetricTowerExcess := volume_excess_induction_step
  free := row_transform_of_volume_induction
  diagonalIteratedJump := uniform_row_transform_growth
  pole := Compatibility.row_transfer_of_two_stage_lift
  expTower := Compatibility.cutoff_reduction_holds
  base := SubstMap.universal_admissible_point
  minpoly := Compatibility.minpoly_coefficient_height_bound
  exceptional3 := Compatibility.exceptional_of_large_tangent_score_holds
  frames := Compatibility.tangent_height_bound_of_estimates
  quot := Compatibility.quotient_tangent_bound_of_lift
  pairing_radical_bound := Compatibility.nonexceptional_height_bound_holds
  field := Compatibility.pair_place_sum_of_tangent_sum
  hStepInput8 := Compatibility.pair_height_bound_holds
  periodBounds_simplify := Compatibility.bound_of_compatible_derivation_basis

theorem height_bounds_of_effective_gate (gate : ArithmeticCore.V.Vojta.ModelRelationOfPrimeSelection) : CombinedArithmeticBounds heightThreshold5 :=
  combined_bounds_at_height_threshold2 counting_prerequisites rational_extension_prerequisites rational_place_prerequisites ArithmeticCore.V.Vojta.baseBound_properties (inputs_of_fourfold_lift gate) uniform_integer_vanishing
    number_field_vanishing_reduction

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly
