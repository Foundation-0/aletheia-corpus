/- Reading edition
Combines arithmetic estimates, finite place facts and logarithmic Wronskian bounds to
derive two families of height inequalities after eleven growth jumps.
-/

import P.GeometricBounds.Q.QuantitativeInputsAssembly
import P.Vojta.S.SizeBoundFromIteratedLift
import P.Vojta.C.CountingElementsOfBoundedAlgebraicSize
import P.Vojta.A.AlgebraicRootSizeViaRegularSystems
import P.Vojta.M.MinimalPolynomialSizeFromBoxEstimates
import P.Vojta.B.BoundedFactorizationOverOneGenerator
import P.Vojta.A.AlgebraicDerivativeGrowthByDegree
import P.Vojta.A.AssembledLogJacobianBounds
import P.Vojta.P.PrimeLocalizationDetectsNonintegrality
import P.Vojta.S.SimpleRootLogDerivativeEstimate
import P.Vojta.S.SeparatedRootCoefficientEstimates
import P.Vojta.C.CriticalPointAtNearestRootDistance
import P.Vojta.D.DerivationLiftToAlgebraicClosure
import P.Vojta.A.AlgebraicLogDerivativeControl
import P.Vojta.P.PrimitiveElementSizeBounds
import P.Vojta.G.GenericRegularPointViaAdjugate
import P.Vojta.R.RegularityViaAugmentedJacobian
import P.Vojta.T.TruncatedCountFinitePlaceFormula
import P.Arithmetic.E.EffectiveBoundsFinalAssembly
import P.Arithmetic.L.LogDerivativeEscapeReduction
import P.Arithmetic.D.DivisorialValuationRestriction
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
import P.Arithmetic.C.ChangeOfTranscendenceBasis
import P.Arithmetic.E.EffectiveMonicRelation
import P.Arithmetic.S.SizeBoundedIntegralityTransfer
import P.Arithmetic.T.TrailingCoefficientValuationCriterion

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.ProofSteps

theorem assemble_quantitative_inputs {G : ℕ → ℕ} (h₀ : Good G) (additionLawsExistIff : HoldsAbove G^[99 ^ 0] Size2.BoxEstimates) : QuantitativeInputs (jump2 G) := by
  have h₁ := h₀.jump2
  have l := EffectiveDerivationBounds.derivation_height_steps
  have lb := log_derivative_extension (TensorValuationExtension.algebraic_control_from_root_bounds TensorValuationExtension.simple_root_log_derivative_bound TensorValuationExtension.separated_root_coeff_bound TensorValuationExtension.nearest_root_critical_point)
    TensorValuationExtension.derivation_lift_to_algebraic_closure
  have un := derivation_integrality transcendence_basis_alg_size valuation_integrality_criterion valuation_power_relation lb derivative_clears_integral_elements
  have hPole := l.pole (l.finite LogJacobianBounds.exists_pole_valuation l.place)
  have ce := h₀.holds_above_succ_of_lift 0 fun _ h => HeightTransfer2.alg_of_size_count_of_lift _ _ h
  have hLiftZero := h₀.holds_above_succ_of_lift 0 fun _ h => HeightTransfer2.heightTransfer_holds _ _ h (additionLawsExistIff.at h₀ 0)
  have hAboveSucc := h₀.holds_above_succ_of_lift 0 fun _ h => HeightTransfer2.minpoly_size_of_box_estimates _ _ h (additionLawsExistIff.at h₀ 0)
  have fa := h₀.holds_above_succ_of_lift 1 fun _ h => HeightTransfer2.bounded_factorization_of_root_bound _ _ h (additionLawsExistIff.at h₀ 1) (hLiftZero.at h₀ 1)
  have al := h₀.holds_above_succ_of_lift 1 fun _ h => l.logDeriv6 hPole _ _ h (additionLawsExistIff.at h₀ 1) (ce.at h₀ 1) (hAboveSucc.at h₀ 1)
  have hSimple := h₀.holds_above_succ_of_lift 2 fun _ h => l.simple _ _ h (additionLawsExistIff.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have hLiftField := h₀.holds_above_succ_of_lift 0 fun _ h => Field.generator_bound_holds _ _ h (additionLawsExistIff.at h₀ 0)
  have re := h₀.holds_above_succ_of_lift 0 fun _ h => change_of_transcendence_basis transcendence_basis_alg_size _ _ h (additionLawsExistIff.at h₀ 0)
  have ge := h₀.holds_above_succ_of_lift 1 fun _ h =>
    effective_monic_relation transcendence_basis_alg_size LogJacobianBounds.finite_dual_derivations_exist _ _ h (additionLawsExistIff.at h₀ 1) (hLiftField.at h₀ 1)
  have hLiftTwo := h₀.holds_above_succ_of_lift 2 fun _ h => integrality_transfer transcendence_basis_alg_size derivative_unit_drop valuation_integrality_criterion valuation_power_relation
    valuation_domination coordinate_valuation_props un iterated_derivative_bounds _ _ h (additionLawsExistIff.at h₀ 2) (ge.at h₀ 2)
  have st := h₀.holds_above_succ_of_lift 3 fun _ h =>
    small_derivative_criterion derivative_unit_drop derivation_det_facts _ _ h (additionLawsExistIff.at h₀ 3) (re.at h₀ 3) (hLiftTwo.at h₀ 3)
  exact ⟨h₁, LogJacobianBounds.exists_pole_valuation, LogJacobianBounds.dual_derivations_exist, LogJacobianBounds.derivation_eq_zero_of_basis,
    Complete2.IdealSheafHeightBounds.derive_log_derivative_escape LogJacobianBounds.exists_pole_valuation l.place Complete2.IdealSheafHeightBounds.divisorial_comap_of_algebraic,
    coordinate_valuation_props, lb, derivation_det_facts, derivative_unit_drop, derivative_clears_integral_elements, Field.regular_system_generic_lift,
    Field.regularity_of_specialisation, importedCharts.trunc_count_properties, additionLawsExistIff.next h₀, ce.next h₀,
    h₀.holds_above_jump_of_iterated_lift fun _ h => Size2.effective_noether_normalization _ _ h (additionLawsExistIff.at h₀ 0).1 (additionLawsExistIff.at h₀ 0).2.2.2.1,
    ge.next h₀, re.next h₀, st.next h₀,
    h₁.holds_above_jump_of_iterated_lift fun _ h => HeightTransfer2.algebraic_derivative_growth_reduction TensorValuationExtension.simple_root_log_derivative_bound TensorValuationExtension.separated_root_coeff_bound TensorValuationExtension.nearest_root_critical_point _ _ h
      ((additionLawsExistIff.next h₀).at h₁ 0) ((hLiftZero.next h₀).at h₁ 0) ((hAboveSucc.next h₀).at h₁ 0),
    h₁.holds_above_jump_of_iterated_lift fun _ h => l.model _ _ h ((additionLawsExistIff.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((hSimple.next h₀).at h₁ 0)⟩

theorem height_inequalities_hold_above (p : CombinedExplicitBoundsForm.LogJacobianAndSpanSteps) (s : Preliminaries) (hFacts : ArithmeticModel.FinitePlaceFacts) (localPairScore : Curves2.pairScoreBounds)
    (lower : Curves2.badPlaceSumBound) (forms2 : LogWronskianValuationBound) {G₀ G : ℕ → ℕ} (h₀ : Good G) (hDomination : ∀ b, G₀ b ≤ G b) :
    (ProofSteps.chartBoundsStatement G₀ → HoldsAbove (jump2^[11] G) (UniformBoundsAtReciprocalSucc AllUniformBounds)) ∧
      (LogarithmicPeriodBounds G₀ → HoldsAbove (jump2^[11] G) (UniformBoundsAtReciprocalSucc fun d _ => NormalizedDifferenceHeightBound d)) := by
  have t := assemble_quantitative_inputs (h₀.jump_iterate_step_bounded 3) fun _ h => size_holds_of_iterated_lift _ _ ⟨h₀, h⟩
  have le := fun b => ((hDomination b).trans (h₀.jump_iterate_mono 0 3 b)).trans ((h₀.jump_iterate_step_bounded 3).le_jump b)
  have hIterUnfold : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[11] G = f (f (f (f (f (f (f (f (f^[3] G)))))))) := fun _ => rfl
  rw [hIterUnfold]
  generalize jump2 (jump2^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.jump2.jump2.jump2.jump2
  have up := fun b => (((h₄.le_jump b).trans (h₄.jump2.le_jump b)).trans (h₄.jump2.jump2.le_jump b)).trans
    (h₄.jump2.jump2.jump2.le_jump b)
  have hMain := uniform_count_consequences_of_inputs t p hFacts h₈ (fun b => (le b).trans (up b)) up (auxiliary_form_exists_of_inputs t p forms2)
  exact ⟨fun v => arithmetic_consequence_after_jump s localPairScore lower h₈.jump2.jump2 (hMain.1 v),
    fun v _ h => hMain.2 v _ fun b => (h₈.jump2.jump2.iterate_le_of_le_ninety_nine (by norm_num) b).trans (h b)⟩

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
