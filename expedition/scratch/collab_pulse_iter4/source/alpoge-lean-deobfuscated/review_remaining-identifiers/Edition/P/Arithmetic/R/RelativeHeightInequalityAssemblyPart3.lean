/- Reading edition
Groups model, local arithmetic, and tangent estimates and combines them with projective
bounds to derive relative height inequalities with explicit constants.
-/

import P.Arithmetic.E.ExplicitPrimeSelectionEstimatePart3
import P.Arithmetic.T.TangentSystemHeightIterationPart2
import P.Vojta.W.WittChartLeadingCoefficientAssemblyPart2
import P.Vojta.I.InputStepSpecializationPart2
import P.Vojta.S.SimpleRootWeightGrowthPart2
import P.Vojta.W.WeightedWittRootSumsFromSimpleRootsPart2
import P.Vojta.F.ForwardStepWeightTransferPart3
import P.Vojta.H.HouseBoundsForSpecializationPart2
import P.Vojta.I.IteratedGrowthPowerBoundsPart2
import P.Vojta.W.WeightedRootSumsToWittChartIdentitiesPart2
import P.Vojta.B.BoundedDegreeOneRepresentationPart2
import P.Vojta.P.PerturbationLiftConstantBoundPart2
import P.Vojta.Q.QuantitativeInputsAssemblyPart2
import P.Vojta.I.IntegerPolynomialCoefficientSizeBoundsPart2
import P.Vojta.N.NewtonPowerSumUniversalPolynomialsPart2
import P.Vojta.H.HeightBoundsForPolynomialQuotientsPart2
import P.Vojta.W.WittRootExpansionFromForwardStepPart2
import P.Vojta.G.GenericWittVanishingSpecializationPart2
import P.Vojta.G.GenericRootFactorFieldsPart2
import P.Vojta.W.WittWeightBoundsForLaurentModelsPart2
import P.Vojta.S.StandardModelGrowthAssemblyPart2
import P.Vojta.W.WittTaylorExpansionForLaurentFramesPart2
import P.Vojta.W.WeightedWittSectionsAndFrobeniusLiftsPart2
import P.Vojta.B.BoundedLaurentFramePresentationPart2
import P.Vojta.W.WittInputsAndLatticeCorePart2
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.L.LocalArithmeticUnitAssemblyPart2
import P.Arithmetic.L.LeadingMinorColumnExchangePart2
import P.Vojta.C.CutOutInWeightViaDerivativesPart2
import P.Arithmetic.I.IntegralScalingHeightEstimatesPart2
import P.Arithmetic.P.PointModelIngredientsAssemblyPart3
import P.Arithmetic.P.PowerSeriesSimpleRootLiftingPart2
import P.Arithmetic.G.GenericCoefficientListBoundsPart2
import P.Arithmetic.R.RootSeparatedCoefficientBoundsPart2
import P.Arithmetic.C.CompanionCharpolyEvaluationPart2
import P.Arithmetic.P.PowerSeriesLinearFactorSplittingPart2
import P.Arithmetic.P.PowerSeriesPolynomialInductionStepPart2
import P.Arithmetic.N.NonarchimedeanRationalApproximationPart2
import P.Arithmetic.R.RootValuationCongruenceInductionPart2
import P.Arithmetic.N.NearestCriticalShiftConstructionPart2
import P.Arithmetic.I.InverseFactorialNormMonotonicityPart2
import P.Arithmetic.A.AffineRootAndCriticalPointNormalizationPart2
import P.Arithmetic.U.UnitRootLogBoundInductionPart2
import P.Arithmetic.T.TaylorRootLogRatioIdentitiesPart2
import P.Arithmetic.P.PrimeIntegralRootValuationPart2
import P.Arithmetic.N.NonzeroRootConstantCoefficientPart2
import P.Vojta.R.RegularSystemLiftFromPrimeIdealsPart3
import P.Vojta.I.IndependentVariableRelationTransferPart2
import P.Vojta.M.MonicRootRelationTransferPart2
import P.Vojta.C.ClearingFromQuantitativeInputsPart2
import P.Vojta.S.SelectedPlacePositiveLogBoundPart2
import P.Vojta.E.EvaluatedWittFiltrationLawsPart2
import P.Elimination.W.WittGridEliminationAndCertificatesPart2
import P.NumberFields.D.DegreeDiscriminantHeightScalePropertiesPart2
import P.NumberFields.L.LargeNormTranslateFromIdealApproximationPart2
import P.NumberFields.F.FinitePlaceUniformizersFromApproximationPart2
import P.NumberFields.A.ArchimedeanBoundFromPlacementPart2
import P.NumberFields.A.AuxiliaryHeightTransferProofPart2

namespace ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.ExtendedVars ArithmeticCore.ExtendedVars.PrimeDefects ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2

structure ModelIngredients : Prop where
  choice : LocalAgreementReduction
  model : ColumnExchangeModelReduction
  gate : TangentHeightAuxiliaryReduction
  lim_mem : TowerExponentReduction

structure LocalArithmeticIngredients : Prop where
  congruence : rootLogDerivExponentReduction
  minorData2 : RootSeriesFactorizationReduction
  bounds2 : ResidueRatioPlaceReduction
  minor : LogFactorMinor
  slot_optional_label_card_le : PlaceRestrictionFormulas
  rowBound : RamificationDiscriminantBound
  complementaryBound : ComplementaryHeightBound
  row : finitePlaceBoundReduction
  auxiliary_structure_of_components : LogDerivTangentHeightReduction
  symbols : BoundedIntegralSymbols

structure TangentTransferInputs : Prop where
  tangent : CharZeroFieldReduction
  arithmetic_action_preserves_curve : PowerSeriesLifting
  next : StateReductionOfLift
  zero : ZeroDimensionalHeightBound
  relation : FormalTangentLiftDichotomyReduction
  jacobianMatrix : BoundedTangentCoordinateExtension
  height : charpolyCoeffHeightComparison
  mono : TangentHeightMonotonicity
  step : HeightIterationStep
  sectionFamily_exists : TowerHeightBound
  bounds2 : descentConstantsTowerBound

theorem projective_level_seven_bound (s : LaurentFrameAuxiliaryInputs) (a : ℕ) : HoldsAbove (importedProjectiveLevelBound a 7) (LaurentFrameAuxiliaryBound a) := by
  have up : ∀ i j, i < j → ForwardStep a (importedProjectiveLevelBound a i) (importedProjectiveLevelBound a j) := fun _ _ h => forward_step_projective_level_of_lt growth_properties_hold3 h
  have clear := WittConstruction.clearing_of_quantitative_inputs witt_polynomial_inputs_hold
  have root := simple_root_weight_step a _ _ (up 0 1 (by norm_num))
  exact laurent_frame_auxiliary_bound_of_inputs s explicit_prime_selection_bound_holds heightScale_properties_hold (large_norm_translate_holds fractional_ideal_approximation)
    (Construction15.integral_scaling_of_ideal_bound small_ideal_element_of_approximation) ExplicitInequalities2.period_transfer_of_level_downward_closure AuxiliaryTower.selected_place_height_bound growth_properties_hold3
    iterated_base_growth_add_bound ArithmeticBoundInputs.quotient_height_bound_of_forward_step ArithmeticBoundInputs.specialization_height_bound_step ArithmeticBoundInputs.witt_membership_bound
    ArithmeticBoundInputs.degree_one_representation_step ArithmeticBoundInputs.degree_one_period_input ArithmeticBoundInputs.power_sum_polynomial_exists_after_step ArithmeticBoundInputs.main_statement_holds2
    bounded_monic_equation_step
    (weighted_root_sum_to_chart_transfer a _ _ (up 2 5 (by norm_num)) (simple_root_to_weighted_root_sum a _ _ (up 1 2 (by norm_num)) root))
    (section_expansion_step (generic_section_from_components finite_generic_realizations generic_vanishing_transfer) a _ _ (up 3 6 (by norm_num))
      (root_expansion_from_forward_step a _ _ (up 1 3 (by norm_num)) root)
      (base_multiple_from_root_expansion a _ _ (up 2 3 (by norm_num)) (root_expansion_from_forward_step a _ _ (up 1 2 (by norm_num)) root))
      (operators_from_witt_perturbations clear a _ _ (up 1 3 (by norm_num))
        (ArithmeticBoundInputs.witt_perturbation_family_of_forward_step a _ _ (up 0 1 (by norm_num))))
      (elimination_reduction clear PolynomialElimination.elim a _ _ (up 0 3 (by norm_num))))

theorem projective_level_eight_bound (f : LaurentFrameAuxiliaryInputs) (s : ModelIngredients) (a : ℕ) : TangentHeightAuxiliaryBound a (importedProjectiveLevelBound a 8) :=
  s.gate heightScale_properties_hold growth_properties_hold3 (s.choice (ramified_uniformizer_reduction fractional_ideal_approximation) (archimedean_bound_holds small_ideal_element_of_approximation))
    (One.generic_auxiliary_existence_of_inputs PeriodRepresentation.weighted_span_laws One.bordered_minor_linear_combination exists_weighted_witt_auxiliary generic_witt_approximation_holds adapted_rescaling_representation_holds) a _ _
    (forward_step_projective_level_of_lt (i := 7) growth_properties_hold3)
    (s.model polynomial_bound_properties2 growth_properties_hold3 a _ _ (forward_step_projective_level_of_lt (i := 4) growth_properties_hold3)
      (point_model_from_relative_height_bounds (RelativeHeightBounds.point_model_ingredients_of_growth_properties growth_properties_hold3) a Main7.SubstMap.regular_system_lift_holds Derivations2.independent_relations_specialize
        Derivations2.frame_relations_specialize _ fun _ => le_rfl))
    (projective_level_seven_bound f a _ fun _ => le_rfl)

open One PrimeDefects.InvariantTangentHeightBound in
theorem invariant_tangent_height_bound_of_inputs (s : LocalArithmeticIngredients) : InvariantTangentHeightBound :=
  have split := splitting_from_root_lift_and_companion power_series_simple_root_lifting split_companion_aeval_charpoly
  have roots := root_log_deriv_bounds_of_steps taylor_log_ratio_identity constant_coeff_ne_zero_of_nonzero_root rescaled_nearest_root shift_assembly max_one_inv_abs_factorial_mono root_valuation_of_coeff_valuations weighted_sum_log_deriv_congruence
    general_step root_log_deriv_integral_step_of_aux_bounds root_valuation_step_of_auxiliary_bounds split_companion_aeval_charpoly split coeff_bound_of_critical_points_away_from_one
  have minorData2 := s.minorData2 reflected_auxiliary_list_properties split
  have bounds2 := s.bounds2 reflected_auxiliary_list_properties minorData2 roots.1 roots.2 (s.congruence split_companion_aeval_charpoly split coeff_bound_of_critical_points_away_from_one)
  s.symbols reflected_auxiliary_list_properties (s.auxiliary_structure_of_components bounds2 (s.minor minorData2) s.slot_optional_label_card_le s.complementaryBound (s.row bounds2 s.rowBound))

theorem sourceRelativeAt.mono {r n C E C' E' : ℕ} (h : sourceRelativeAt r n C E) (hC : C ≤ C') (hE : E ≤ E') :
    sourceRelativeAt r n C' E' := fun k F _ _ _ _ _ hr x h₀ h₁ => by
  have low := (ExplicitAbc.imported_projective_level_bound_properties E' k).2.2.2.1 C E hE
  have high := (ExplicitAbc.imported_projective_level_bound_properties E' k).2.1 C C' hC
  have := h k F hr x h₀ h₁
  unfold ExplicitAbc.fieldErrorTerm logRootDiscriminant at low high
  linarith

theorem assemble_relative_height_inequalities (f : LaurentFrameAuxiliaryInputs) (g : ModelIngredients) (y : LocalArithmeticIngredients) (s : TangentTransferInputs) :
    (∀ r n, sourceRelativeAt r n (descentHeightConstant r n) (descentLevelConstant r n)) ∧ ExplicitRelativeHeightInequality :=
  have fibre := RelativeHeightBounds.point_model_ingredients_of_growth_properties growth_properties_hold3
  have main := s.sectionFamily_exists heightScale_properties_hold (s.next QuantitativeMatrixDescent.cut2)
    (fun d => s.zero d _ _ (forward_step_projective_level_of_lt (i := 2) growth_properties_hold3) (of_forward_step_at_succ_level fibre d fibre.root 1) (regular_system_elimination_at_level_add_two fibre d 0))
    s.height (s.step heightScale_properties_hold growth_properties_hold3 s.tangent
      (fun d => s.relation s.arithmetic_action_preserves_curve d _ _ (forward_step_projective_level_of_lt (i := 2) growth_properties_hold3) (of_forward_step_at_succ_level fibre d fibre.height 1)
        (regular_system_elimination_at_level_add_two fibre d 0))
      s.jacobianMatrix s.height s.mono (invariant_tangent_height_bound_of_inputs y) (g.lim_mem heightScale_properties_hold growth_properties_hold3 (projective_level_eight_bound f g)))
  ⟨main, fun r n => (main r n).mono (s.bounds2 growth_properties_hold3 r n).1 (s.bounds2 growth_properties_hold3 r n).2⟩

end ArithmeticCore.UniformExplicitBoundsForm
