/- Reading edition
Packages model, local arithmetic, and tangent estimates and combines them to obtain
relative height inequalities with both parameterized and explicit constants.
-/

import P.Arithmetic.E.ExplicitPrimeSelectionEstimatePart2
import P.Arithmetic.C.CharpolyTangentHeightDescent
import P.Vojta.A.AdaptedBasisWittCoefficientFormula
import P.Vojta.L.LinearModelWittInputBounds
import P.Vojta.S.SimpleRootAndSpecializationGrowth
import P.Vojta.W.WeightedWittSpanAndInterpolationBounds
import P.Vojta.E.EliminationBoundsAfterForwardStep
import P.Vojta.W.WeightedRootSumChartIdentityTransfer
import P.Vojta.D.DegreeOneRepresentationBounds
import P.Vojta.E.EffectiveWittPerturbationFamilies
import P.Vojta.W.WittMembershipAndRationalHeightBounds
import P.Vojta.L.LaurentChartComplexityBounds
import P.Vojta.N.NewtonPowerSumPolynomialBounds
import P.Vojta.G.GenericWittFamiliesFromLiftedFactors
import P.Vojta.G.GenericWittFrameVanishingTransfer
import P.Vojta.U.UniformWittAuxiliariesFromGenericModels
import P.Vojta.S.StandardModelForwardGrowthEstimates
import P.Vojta.W.WeightedWittTaylorExpansion
import P.Vojta.B.BoundedWittFrobeniusDecomposition
import P.Vojta.L.LaurentPresentationSizeBounds
import P.Vojta.W.WittQuantitativeInputs
import P.Arithmetic.S.SubstitutionJacobianToolkit
import P.Vojta.C.CutOutInWeightDerivativeChains
import P.Arithmetic.I.IntegralScalingAndIdealNorms
import P.Arithmetic.R.RelativeHeightPointModelBundle
import P.Arithmetic.P.PowerSeriesSimpleRootHensel
import P.Arithmetic.C.CompanionCharpolyAndEmbeddings
import P.Arithmetic.C.CoefficientBoundsAndValuationExtension
import P.Arithmetic.P.PowerSeriesRootFactorizationBounds
import P.Arithmetic.G.GeneralRootStepAndRatioCongruence
import P.Arithmetic.N.NonarchimedeanCongruenceStep
import P.Arithmetic.C.CriticalShiftAndRescaling
import P.Arithmetic.U.UnitStepAndPowerSeriesRootEstimates
import P.Vojta.R.RegularSystemLiftFromPrimeIdeals
import P.Vojta.P.PolynomialRelationTransfer
import P.Vojta.W.WittHenselLiftAndHomogeneousClearing
import P.Vojta.A.AuxiliaryTowerHeightBounds
import P.NumberFields.W.WittVanishingAssembly
import P.NumberFields.A.ArchimedeanPlacementAndUnitAdjustment
import P.NumberFields.R.RamifiedUniformizerReductionProof
import P.NumberFields.Q.QuotientHeightStepProof

namespace ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.ExtendedVars ArithmeticCore.ExtendedVars.PrimeDefects ArithmeticCore.NumberFields
  ArithmeticCore.NumberFields.Constants2

structure ModelIngredients : Prop where
  choice : LocalAgreementReduction2
  model : ColumnExchangeModelReduction2
  gate : TangentHeightAuxiliaryReduction2
  torAction : TowerExponentReduction2

structure LocalArithmeticIngredients : Prop where
  congruence : rootLogDerivExponentReduction
  splitting2 : ConjugateRootFactorization
  bounds2 : LocalLogFactorBound
  minor : LogFactorMinor
  slot_optional_label_card_le : PlaceRestrictionFormulas
  rowData2 : RamificationDiscriminantBound
  complementaryBound : ComplementaryHeightBound
  row : finitePlaceBoundReduction
  auxiliary_structure_of_components : LogDerivTangentHeightReduction2
  symbols : BoundedIntegralSymbols

structure TangentIngredients : Prop where
  tangent : CharZeroFieldReduction
  base26 : PowerSeriesLifting
  next : StateReductionOfLift
  zero : ZeroDimensionalHeightBound
  relation : TangentRelation
  jacobianMatrix : BoundedTangentCoordinateExtension2
  height : charpolyCoeffHeightComparison
  mono : TangentHeightMonotonicity2
  step : HeightIterationStep
  chainBound : TowerHeightBound
  bounds2 : descentConstantsTowerBound

theorem projective_level_seven_bound (s : LaurentFrameAuxiliaryInputs) (a : ℕ) :
    HoldsAbove (importedProjectiveLevelBound a 7) (LaurentFrameAuxiliaryBound a) := by
  have up : ∀ i j, i < j → ForwardStep a (importedProjectiveLevelBound a i) (importedProjectiveLevelBound a j) := fun _ _ h => forward_step_projective_level_of_lt growth_properties_hold3 h
  have clear := Lifts3.clearing_of_quantitative_inputs witt_polynomial_inputs_hold
  have root := simple_root_weight_step a _ _ (up 0 1 (by norm_num))
  exact laurent_frame_auxiliary_bound_of_inputs s explicit_prime_selection_bound_holds heightScale_properties_hold (large_norm_translate_holds fractional_ideal_approximation)
    (IntegralScaling.integral_scaling_of_ideal_bound small_ideal_element_of_approximation) ExplicitInequalities2.period_transfer_of_level_downward_closure
        Finite2.selected_place_height_bound growth_properties_hold3
    iterated_base_growth_add_bound ArithmeticBoundInputs.quotient_height_bound_of_forward_step ArithmeticBoundInputs.specialization_height_bound_step
        ArithmeticBoundInputs.witt_membership_bound
    ArithmeticBoundInputs.period_cover_bound_after_forward_step ArithmeticBoundInputs.degree_one_period_input ArithmeticBoundInputs.power_sum_polynomial_exists_after_step
        ArithmeticBoundInputs.power_sum_auxiliary_after_forward_step
    bounded_monic_equation_step
    (weighted_root_sum_to_chart_transfer a _ _ (up 2 5 (by norm_num))
        (simple_root_to_weighted_root_sum a _ _ (up 1 2 (by norm_num)) root))
    (section_expansion_step (generic_section_from_components finite_generic_realizations generic_vanishing_transfer) a _ _
        (up 3 6 (by norm_num))
      (root_expansion_from_forward_step a _ _ (up 1 3 (by norm_num)) root)
      (base_multiple_from_root_expansion a _ _ (up 2 3 (by norm_num))
          (root_expansion_from_forward_step a _ _ (up 1 2 (by norm_num)) root))
      (operators_from_witt_perturbations clear a _ _ (up 1 3 (by norm_num))
        (ArithmeticBoundInputs.witt_perturbation_family_of_forward_step a _ _ (up 0 1 (by norm_num))))
      (elimination_reduction clear PolynomialElimination.elim a _ _ (up 0 3 (by norm_num))))

theorem projective_level_eight_bound (f : LaurentFrameAuxiliaryInputs) (s : ModelIngredients) (a : ℕ) : TangentHeightAuxiliaryBound2 a (importedProjectiveLevelBound a 8) :=
  s.gate heightScale_properties_hold growth_properties_hold3 (s.choice (ramified_uniformizer_reduction fractional_ideal_approximation)
      (archimedean_bound_holds small_ideal_element_of_approximation))
    (One.generic_auxiliary_existence_of_inputs PeriodRepresentation.weighted_span_laws One.bordered_minor_linear_combination exists_weighted_witt_auxiliary generic_witt_approximation_holds
        adapted_rescaling_representation_holds) a _ _
    (forward_step_projective_level_of_lt (i := 7) growth_properties_hold3)
    (s.model polynomial_bound_properties2 growth_properties_hold3 a _ _ (forward_step_projective_level_of_lt (i := 4) growth_properties_hold3)
      (point_model_from_relative_height_bounds (Fibre2.point_model_ingredients_of_growth_properties growth_properties_hold3) a HeightBounds3.SubstMap.regular_system_lift_holds
          FrameSpecialization.independent_relations_specialize
        FrameSpecialization.frame_relations_specialize _ fun _ => le_rfl))
    (projective_level_seven_bound f a _ fun _ => le_rfl)

open One PrimeDefects.InvariantTangentHeightBound in
theorem assemble_local_arithmetic (s : LocalArithmeticIngredients) : InvariantTangentHeightBound :=
  have split := splitting_from_root_lift_and_companion power_series_simple_root_lifting split_companion_aeval_charpoly
  have roots := root_log_deriv_bounds_of_steps taylor_log_ratio_identity constant_coeff_ne_zero_of_nonzero_root rescaled_nearest_root shift_assembly max_one_inv_abs_factorial_mono
      root_valuation_of_coeff_valuations weighted_sum_log_deriv_congruence
    general_step root_log_deriv_integral_step_of_aux_bounds root_valuation_step_of_auxiliary_bounds split_companion_aeval_charpoly split coeff_bound_of_critical_points_away_from_one
  have splitting2 := s.splitting2 reflected_auxiliary_list_properties split
  have bounds2 := s.bounds2 reflected_auxiliary_list_properties splitting2 roots.1 roots.2
      (s.congruence split_companion_aeval_charpoly split coeff_bound_of_critical_points_away_from_one)
  s.symbols reflected_auxiliary_list_properties (s.auxiliary_structure_of_components bounds2 (s.minor splitting2) s.slot_optional_label_card_le s.complementaryBound
      (s.row bounds2 s.rowData2))

theorem sourceRelativeAt.mono {r n C E C' E' : ℕ} (h : sourceRelativeAt r n C E) (hC : C ≤ C') (hE : E ≤ E') :
    sourceRelativeAt r n C' E' := fun k F _ _ _ _ _ hr x h₀ h₁ => by
  have low := (ExplicitAbc.imported_projective_level_bound_properties E' k).2.2.2.1 C E hE
  have high := (ExplicitAbc.imported_projective_level_bound_properties E' k).2.1 C C' hC
  have := h k F hr x h₀ h₁
  unfold ExplicitAbc.fieldErrorTerm logRootDiscriminant at low high
  linarith

theorem assemble_relative_height_inequalities (f : LaurentFrameAuxiliaryInputs) (g : ModelIngredients) (y : LocalArithmeticIngredients) (s : TangentIngredients) :
    (∀ r n, sourceRelativeAt r n (descentHeightConstant r n) (descentLevelConstant r n)) ∧ ExplicitRelativeHeightInequality :=
  have fibre := Fibre2.point_model_ingredients_of_growth_properties growth_properties_hold3
  have main := s.chainBound heightScale_properties_hold (s.next Growth5.cut2)
    (fun d => s.zero d _ _ (forward_step_projective_level_of_lt (i := 2) growth_properties_hold3) (of_forward_step_at_succ_level fibre d fibre.root 1)
        (regular_system_elimination_at_level_add_two fibre d 0))
    s.height (s.step heightScale_properties_hold growth_properties_hold3 s.tangent
      (fun d => s.relation s.base26 d _ _ (forward_step_projective_level_of_lt (i := 2) growth_properties_hold3)
          (of_forward_step_at_succ_level fibre d fibre.height 1)
        (regular_system_elimination_at_level_add_two fibre d 0))
      s.jacobianMatrix s.height s.mono (assemble_local_arithmetic y) (g.torAction heightScale_properties_hold growth_properties_hold3 (projective_level_eight_bound f g)))
  ⟨main, fun r n => (main r n).mono (s.bounds2 growth_properties_hold3 r n).1 (s.bounds2 growth_properties_hold3 r n).2⟩

end ArithmeticCore.UniformExplicitBoundsForm
