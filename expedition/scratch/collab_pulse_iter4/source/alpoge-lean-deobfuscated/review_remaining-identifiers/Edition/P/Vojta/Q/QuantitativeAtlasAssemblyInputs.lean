/- Reading edition
Organizes quantitative and arithmetic hypotheses into structures and combines them to
derive explicit tangent minor, radical, atlas place, and small point bounds.
-/

import P.Vojta.A.AtlasValuationAndHeightTransfer
import P.Vojta.L.LogJacobianPlaceSumBoundStatements
import P.Vojta.Q.QuantitativeAtlasInputAssembly

namespace ArithmeticCore.V.AtlasAssembly
open ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta

structure BoundedParameterInputs : Prop where
  growth_properties_hold3 : GrowthIterationProperties
  bounded : PolynomialBoundProperties
  parameters : ∀ a, boundedAlgebraicRelation a (baseGrowth a)^[81]
  finitePlaceDiscriminantBounds : AbcCriteria.Compatibility.FinitePlaceRamificationDiscriminantBounds
  padicRowReduction : One.PadicCorrectionRowReduction
  minpoly : Main7.Compatibility.MinpolyCoefficientHeightBound
  placeLogSum : SmallHeight.PlaceLogJacobianBound
  quot : holdsAfterForwardStep QuotientHeightBound
  tangent : holdsAfterForwardStep TangentUniquenessAndQuotientBounds
  root : holdsAfterForwardStep Lang2.ImplicitDerivativeHeightBound

structure AbsoluteValueAndBasisInputs : Prop where
  productFormulaProperties : Complete2.ProductFormulaProperties
  dual : Complete2.DualBasisAndAlgebraicRelations
  logNorm3 : AtlasValuationAssembly → AtlasValuationProperties

structure TangentMinorAssemblyInputs : Prop where
  complement : TangentComplementTrichotomy
  assemble_tangent_minor_place_sum : TangentMinorPlaceSumAssembly
  logHeight_aeval_rat_le : PolynomialEvalHeightBound2
  locally_realizable_of_surjective : RealizabilityTransfer
  nonexceptional_lift_exists : LiftAssemblyStatement
  row_denominator_bound : RowDenominatorAssembly
  triangular_elimination_exists : TriangularEliminationAssembly
  assemble_specialization_denominator : SpecializationDenominatorAssembly
  exceptional_or_place_sum_bound : ExceptionalDichotomyAssembly
  assemble_iterated_exceptional_bound : IteratedExceptionalBound
  place_sum_linear_bound : PlaceSumLinearAssembly
  tower_bound_of_rank_descent_growth : BudgetComparisonAssembly
  assemble_final_tangent_minor_bound : FinalBoundAssembly
  exceptional_case_split_assembly : ExceptionalSplitStatement
  unit_equation_height_bound : UnitEquationHeightStatement

structure AtlasArithmeticAssemblyInputs : Prop where
  transfer_log_jacobian_estimates : GermJacobianPlaceSumAssembly
  germ_local_membership_of_integrality : SizedMembershipAssembly
  alg_of_size_finite_card_le2 : BoundedAlgebraicElementCount
  dual_basis_iterated_weight_bound : CoordinateDerivativeSetAssembly
  assemble_constraint_reduction : ValuationTransferReduction
  local_place_bounds_of_reduction : ValuationCoverTransferAssembly
  assemble_log_jacobian_witness : LogJacobianWitnessAssembly
  assemble_parameter_height_bound : ParameterHeightAssembly
  variety_point_local_realization : VarietyPointLocalRealization
  atlas_local_integrality : AtlasValuationAssembly
  assemble_atlas_frame_transfer : AtlasFrameTransferAssembly
  assemble_genus_place_bound : SmallPointBoundAssembly
  assemble_atlas_tower_bounds : FrameAndPositivityAssembly

theorem assemble_explicit_tangent_minor (t : QuantitativeInputs) (k : BoundedParameterInputs) (s : TangentMinorAssemblyInputs) : ExplicitTangentMinorEstimate :=
  s.assemble_final_tangent_minor_bound
    (s.assemble_iterated_exceptional_bound k.minpoly t.reg t.extension t.mult t.adjoin
      (s.exceptional_or_place_sum_bound k.bounded t.reg t.mult s.locally_realizable_of_surjective
        (s.nonexceptional_lift_exists k.growth_properties_hold3 k.bounded k.parameters t.extension t.above)
        (s.assemble_specialization_denominator t.reg t.extension t.mult s.logHeight_aeval_rat_le s.locally_realizable_of_surjective t.lift t.basis
          (s.row_denominator_bound k.finitePlaceDiscriminantBounds k.padicRowReduction t.ball))
        (s.triangular_elimination_exists t.reg t.linear t.dependent)
        s.complement
        (s.assemble_tangent_minor_place_sum k.finitePlaceDiscriminantBounds)))
    (s.place_sum_linear_bound k.growth_properties_hold3 k.bounded k.placeLogSum k.quot k.tangent k.root) (s.tower_bound_of_rank_descent_growth t.mult)

theorem assemble_tangent_and_radical_bounds (t : QuantitativeInputs) (k : BoundedParameterInputs) (s : TangentMinorAssemblyInputs) : ExplicitTangentAndRadicalBounds :=
  ⟨s.exceptional_case_split_assembly t.reg t.extension t.above t.dependent (assemble_explicit_tangent_minor t k s), s.unit_equation_height_bound k.bounded (assemble_explicit_tangent_minor t k s)⟩

theorem assemble_explicit_atlas_bounds (t : QuantitativeInputs) (k : BoundedParameterInputs) (k' : AbsoluteValueAndBasisInputs) (s : AtlasArithmeticAssemblyInputs) (h : ExplicitTangentMinorEstimate) :
    ExplicitAtlasPlaceBound ∧ positivity_explicit2 :=
  have transfer := s.assemble_constraint_reduction k'.productFormulaProperties t.reg t.equation2
  have chart2 := s.local_place_bounds_of_reduction k'.productFormulaProperties t.reg transfer
  have logNorm3 := k'.logNorm3 s.atlas_local_integrality
  s.assemble_atlas_tower_bounds
    (s.assemble_atlas_frame_transfer k'.productFormulaProperties k'.dual t.reg s.variety_point_local_realization logNorm3 (s.germ_local_membership_of_integrality t.reg t.dependent) s.alg_of_size_finite_card_le2
      (s.dual_basis_iterated_weight_bound t.reg t.linear) chart2 (s.assemble_log_jacobian_witness k'.productFormulaProperties t.reg t.linear transfer)
      (s.assemble_parameter_height_bound k'.productFormulaProperties k.growth_properties_hold3 k.bounded k.root t.reg t.dependent transfer)
      (s.transfer_log_jacobian_estimates k'.productFormulaProperties t.reg t.linear t.dependent))
    h (s.assemble_genus_place_bound k'.productFormulaProperties k'.dual s.variety_point_local_realization logNorm3 chart2)

end ArithmeticCore.V.AtlasAssembly
