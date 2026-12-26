/- Reading edition
Combines tangent place sum bounds and auxiliary parameter estimates to reduce the uniform
cone height bound to ten successive growth jumps.
-/

import P.GeometricBounds.C.CoordinateFieldPairsAndPlaceTransfer
import P.GeometricBounds.Q.QuantitativeHeightInequalityAssembly
import P.GeometricBounds.C.CurvesAuxiliaryEstimatesBundle
import P.GeometricBounds.M.MainConclusionsAssembly
import P.Vojta.H.HeightBoundForQuotientRepresentations
import P.Vojta.S.SpecializationOfBoundedQuotients
import P.Vojta.I.IntegralRootBoundsFromScalarSupports
import P.Vojta.A.AdmissiblePairPlaceSumFromTangents
import P.Vojta.V.ValuationToAbsoluteValueTransferPart2
import P.Arithmetic.R.RationalPlacesFactsProof
import P.Arithmetic.L.LiftEntropyTransfer
import P.Arithmetic.L.LiftedPairInequalityTransfer
import P.Arithmetic.V.ValuationJacobianWitnessConstruction
import P.Arithmetic.V.ValuationWitnessTransferToPlaces
import P.Arithmetic.V.ValuationJacobianBounds
import P.Arithmetic.P.PlacewiseReductionStep
import P.Arithmetic.U.UnitHeightStep
import P.Arithmetic.P.PlacewiseRegularityBounds
import P.Arithmetic.L.LocalHeightEstimateAtPlaces

namespace ArithmeticCore.MilnorWood2.Cone
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.Complete2 ArithmeticCore.ProofSteps CombinedExplicitBoundsForm

theorem four_jump_bound_of_tangent_frames {G₀ G : ℕ → ℕ} (t : QuantitativeInputs G) (le : ∀ b, G₀ b ≤ G b) (frames : DegreeBoundStatement G₀ G₀) :
    ConePlaceAndPairInputs (jump2 (jump2 (jump2 (jump2 G)))) := by
  have h₀ := t.good
  have h₁ := h₀.jump2
  have h₂ := h₁.jump2
  have h₃ := h₂.jump2
  have pl := product_formula_properties_hold
  have fr : HoldsAbove G^[99 ^ 0] fun H => DegreeBoundStatement H H := fun H h g σ ν _ _ _ _ ρ hc hρ F _ _ hF x v hx =>
    (frames g σ ν ρ hc hρ F hF x v hx).imp (EffectiveHeights.LiftedPairHeightBounds.exceptional_mono ((le g).trans (h g)))
      fun b a a' ha ha' => (b a a' ha ha').trans (add_le_add le_rfl (Nat.cast_le.2 ((le g).trans (h g))))
  have hBase0 := h₀.holds_above_succ_of_lift 0 fun _ h => quot_height_bound_holds _ _ h
  have channelSide := h₀.holds_above_succ_of_lift 0 fun _ h => Field.label_height_of_monic_relation _ _ h (t.additionLawsExistIff.at h₀ 0)
  have hRankSide0 := h₀.holds_above_succ_of_lift 0 fun _ h =>
    valuation_jacobian_bound t.derivativeInput _ _ h (t.additionLawsExistIff.at h₀ 0) (t.absorb_shift.at h₀ 0) (t.bounded_images_form_sublattice.at h₀ 0)
  have hLevel1Field := h₀.holds_above_succ_of_lift 1 fun _ h => Field.independence_of_quotient_bounds _ _ h (t.additionLawsExistIff.at h₀ 1) (hBase0.at h₀ 1)
  have hLevel1Channel := h₀.holds_above_succ_of_lift 1 fun _ h => HeightTransfer2.valuation_to_absolute_value_reduction _ _ h (t.additionLawsExistIff.at h₀ 1) (channelSide.at h₀ 1)
  have hLevel2 := h₀.holds_above_succ_of_lift 2 fun _ h => Compatibility.pair_place_sum_of_tangent_sum _ _ h (t.additionLawsExistIff.at h₀ 2) (hLevel1Field.at h₀ 2) (fr.at h₀ 2)
  have pt := h₀.holds_above_succ_of_lift 2 fun _ h => lift_transfers_bound pl _ _ h (t.additionLawsExistIff.at h₀ 2) (hLevel1Channel.at h₀ 2)
  have fs := h₀.holds_above_succ_of_lift 3 fun _ h => (pair_inequality_transfer pl _ _ h (t.additionLawsExistIff.at h₀ 3) (t.alg_of_size_finite_card_le2.at h₀ 3)).1 (hLevel2.at h₀ 3)
  have sh := h₀.holds_above_succ_of_lift 3 fun _ h => placewise_reduction _ _ h (t.additionLawsExistIff.at h₀ 3) (t.alg_of_size_finite_card_le2.at h₀ 3) (pt.at h₀ 3)
  have hPermContract := h₀.holds_above_succ_of_lift (P := fun H => UnitFrameImprovement H (· = 1)) 4 fun _ h =>
    unit_height_step _ _ h (t.additionLawsExistIff.at h₀ 4) (sh.at h₀ 4) (hRankSide0.at h₀ 4)
  have l₁ := t.additionLawsExistIff.next h₀
  have c₁ := t.alg_of_size_finite_card_le2.next h₀
  have hDualLevel := h₁.holds_above_succ_of_lift 0 fun _ h => IdealSheafHeightBounds.derive_valuation_jacobian_witness t.dual t.ext t.auxEstimate _ _ h (l₁.at h₁ 0)
    (c₁.at h₁ 0) (t.logDeriv6.at h₁ 0) (t.model.at h₁ 0)
  have pa := h₁.holds_above_succ_of_lift 1 fun _ h => IdealSheafHeightBounds.transfer_jacobian_witness_to_places pl _ _ h (l₁.at h₁ 1) (c₁.at h₁ 1)
    ((pt.next h₀).at h₁ 1) (hDualLevel.at h₁ 1)
  have hPermLift := h₁.holds_above_jump_of_iterated_lift (P := fun H => UnitFrameImprovement H fun _ => True) fun _ h => placewise_regularity_bound pl _ _ h ((hPermContract.next h₀).at h₁ 0)
  have hLevel2Pair := h₂.holds_above_succ_of_lift 0 fun _ h => local_height_estimate pl _ _ h ((l₁.next h₁).at h₂ 0) ((pa.next h₁).at h₂ 0)
    (hPermLift.at h₂ 0)
  exact ⟨rational_places_facts_of_complete pl, ArithmeticModel.finite_place_facts,
    ArithmeticModel.discriminant_ramification_bound ArithmeticModel.not_dvd_different_of_not_mem ArithmeticModel.finite_place_facts, Curves2.superelliptic_bound_steps.comparisonData5,
    ((pa.next h₁).next h₂).next h₃, (hLevel2Pair.next h₂).next h₃, (((fs.next h₀).next h₁).next h₂).next h₃⟩

theorem ten_jump_cone_height_reduction (e : CombinedExplicitBoundsForm.LogJacobianAndSpanSteps) (p : Cone.ConeHeightReductionSteps) {G₀ G : ℕ → ℕ} (h₀ : Good G) (hDomination : ∀ b, G₀ b ≤ G b)
    (frames : DegreeBoundStatement G₀ G₀) : HoldsAbove (jump2^[10] G) UniformConeHeightBound := by
  have t := assemble_quantitative_inputs (h₀.jump_iterate_step_bounded 3) fun _ h => size_holds_of_iterated_lift _ _ ⟨h₀, h⟩
  have le := fun b => ((hDomination b).trans (h₀.jump_iterate_mono 0 3 b)).trans ((h₀.jump_iterate_step_bounded 3).le_jump b)
  have hIterUnfold : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[10] G = f (f (f (f (f (f (f (f^[3] G))))))) := fun _ => rfl
  rw [hIterUnfold]
  generalize jump2 (jump2^[3] G) = H at t le
  have h₄ := t.good
  exact uniform_cone_height_after_two_jumps t p h₄.jump2.jump2.jump2.jump2 (fun b => (((h₄.le_jump b).trans (h₄.jump2.le_jump b)).trans
    (h₄.jump2.jump2.le_jump b)).trans (h₄.jump2.jump2.jump2.le_jump b)) (four_jump_bound_of_tangent_frames t le frames) (bounded_section_after_four_jumps t e p)

end ArithmeticCore.MilnorWood2.Cone
