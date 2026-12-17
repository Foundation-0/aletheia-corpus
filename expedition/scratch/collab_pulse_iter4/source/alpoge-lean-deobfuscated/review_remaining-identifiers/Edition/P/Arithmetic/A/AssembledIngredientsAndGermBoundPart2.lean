/- Reading edition
Packages the proof step components into one ingredient record and derives a germ log
Jacobian place sum bound with a tangent minor tower constant.
-/

import P.Arithmetic.A.ArithmeticHeightBoundAssembly
import P.Arithmetic.T.TranscendenceBasisAlgSize
import P.Arithmetic.D.DerivativeUnitDescent
import P.Arithmetic.V.ValuationIntegralityCriterion
import P.Arithmetic.V.ValuationPowerRelation
import P.Arithmetic.V.ValuationCenterAndDomination
import P.Arithmetic.C.CoordinateValuationHelpers
import P.Arithmetic.L.LogDerivativeAdaptedElements
import P.Arithmetic.I.IntegralClosureAdjoin
import P.Arithmetic.I.IteratedDerivationValuation
import P.Arithmetic.I.IteratedImplicitDerivativeBounds
import P.Arithmetic.D.DerivationDeterminantCriterion
import P.Arithmetic.V.ValuationDerivationBoundProof
import P.Arithmetic.I.IntegralityTransferThroughSubalgebras
import P.Arithmetic.D.DerivationRestrictionToSubfields
import P.Arithmetic.D.DivisorialityOverNumberFieldBases
import P.Arithmetic.D.DivisorialValuationRestriction
import P.Arithmetic.L.LogDerivativeEscapeReduction
import P.Vojta.C.CompanionMatricesForRootArithmetic
import P.Vojta.E.ElementaryAlgebraicSizeOperations
import P.Vojta.A.AlgebraicSizeFromScaledMonicRelation
import P.Vojta.C.CharacteristicPolynomialSizeBound
import P.Vojta.S.ScaledMonicRelationFromAlgebraicSize
import P.Vojta.P.PrimeLocalizationDetectsNonintegrality
import P.Vojta.T.TranscendenceDegreeOverRationals
import P.Vojta.R.RationalDerivationsFromDifferentials
import P.Vojta.D.DerivationCoordinatesForPluriForms
import P.Vojta.T.TruncatedCountFinitePlaceFormula
import P.Vojta.A.AlgebraicLogDerivativeControl
import P.Vojta.S.SeparatedRootCoefficientEstimates
import P.Vojta.D.DerivationLiftToAlgebraicClosure
import P.Vojta.C.CriticalPointAtNearestRootDistance
import P.Vojta.S.SimpleRootLogDerivativeEstimate
import P.Vojta.E.ExplicitAtlasBoundConclusionsPart3

namespace ArithmeticCore.EffectiveTranscendence
open StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.V.AtlasAssembly ArithmeticCore.Complete2

theorem arithmetic_proof_inputs : ArithmeticProofInputs where
  sizes := ProofSteps.transcendence_basis_alg_size
  derivation_step := ProofSteps.derivative_unit_drop
  fraction := ProofSteps.valuation_integrality_criterion
  power_relation := ProofSteps.valuation_power_relation
  descend := ProofSteps.valuation_domination
  residue_step := ProofSteps.coordinate_valuation_props
  ramification_modulus2 := ProofSteps.derivation_integrality ProofSteps.transcendence_basis_alg_size ProofSteps.valuation_integrality_criterion ProofSteps.valuation_power_relation
    (ProofSteps.log_derivative_extension (TensorValuationExtension.algebraic_control_from_root_bounds TensorValuationExtension.simple_root_log_derivative_bound TensorValuationExtension.separated_root_coeff_bound TensorValuationExtension.nearest_root_critical_point)
      TensorValuationExtension.derivation_lift_to_algebraic_closure) ProofSteps.derivative_clears_integral_elements
  iterated_derivatives := ProofSteps.iterated_derivative_bounds
  det_criterion := ProofSteps.derivation_det_facts
  derivationExtension := EffectiveDerivationBounds.criterion_drop_finiteness (EffectiveDerivationBounds.pole_to_criterion LogJacobianBounds.exists_pole_valuation EffectiveDerivationBounds.valuation_derivation_bound)
  ideal_sheaf_bound := IdealSheafHeightBounds.derive_log_derivative_escape LogJacobianBounds.exists_pole_valuation EffectiveDerivationBounds.valuation_derivation_bound IdealSheafHeightBounds.divisorial_comap_of_algebraic
  base := IdealSheafHeightBounds.divisorial_over_number_field
  closure := TensorValuationExtension.derivation_lift_to_algebraic_closure
  productFormulaProperties := absolute_value_and_basis_data.productFormulaProperties
  count := importedCharts.trunc_count_properties
  trdeg := trdeg_over_rational
  basis := rational_derivation_basis
  evaluation := pluriform_evaluation_of_basis
  basic := Size2.elementary_algebraic_size_bounds
  monic := Size2.scaled_monic_relation_bound_holds
  charpoly := Size2.characteristic_polynomial_bound_holds
  sizeEstimate := Size2.monic_root_add_mul_bound
  sizeTransfer := Size2.alg_of_size_from_scaled_monic_holds
  baseGrowth := bounded_parameter_data.growth_properties_hold3
  root := bounded_parameter_data.root 0 _ _ ⟨(bounded_parameter_data.growth_properties_hold3 0).1, fun _ => le_rfl⟩
  height := bounded_parameter_data.quot 0 _ _ ⟨(bounded_parameter_data.growth_properties_hold3 0).1, fun _ => le_rfl⟩
  sized := jump_iterate_property.sized
  reg := jump_iterate_property.reg
  regular := germ_local_membership_of_integrality jump_iterate_property.reg jump_iterate_property.dependent
  transfer := assemble_constraint_reduction absolute_value_and_basis_data.productFormulaProperties jump_iterate_property.reg jump_iterate_property.equation2

theorem germ_logJacobian_place_sum_bound : GermLogJacobianPlaceSumBound (fun n β d => tangentMinorTowerBound (n + d) β) fun n β d L => L + tangentMinorTowerBound (n + d) β :=
  transfer_log_jacobian_estimates absolute_value_and_basis_data.productFormulaProperties jump_iterate_property.reg jump_iterate_property.linear jump_iterate_property.dependent _ _ explicit_tangent_minor_estimate

end ArithmeticCore.EffectiveTranscendence
