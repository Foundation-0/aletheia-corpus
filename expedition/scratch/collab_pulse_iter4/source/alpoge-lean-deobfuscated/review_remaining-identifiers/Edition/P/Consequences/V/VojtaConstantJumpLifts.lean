/- Reading edition
Transfers lifts along pointwise jump bounds. Every function dominating
the jump of the imported Vojta constant satisfies QuantitativeInputs.
Iterating the lift compares the jumps at any two strictly ordered indices.
-/

import P.Consequences.P.ProductCompatibilityBoundStatements
import P.Arithmetic.G.GeneratedCotangentEffectiveBounds
import P.Arithmetic.L.LangSpecializationHeightBound
import P.Vojta.H.HeightBoundForQuotientRepresentations
import P.Vojta.S.SpecializationOfBoundedQuotients
import P.Vojta.F.FrameBoundsFromSpecialisedRelations

namespace ArithmeticResults.LogCotangent2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticCore.Effective.GeneratedCotangent2

private theorem baseBound_isGrowth : Good (importedBaseBound E.importedConstantZero importedBlockSize) :=
  (baseBound_properties E.importedConstantZero importedBlockSize uniform_integer_vanishing number_field_vanishing_reduction).1

private theorem jump_iterate_lift (i j k : ℕ) (h : i + j = k) :
    IteratedLift i (ArithmeticCore.V.Vojta.jump2^[j] (importedBaseBound E.importedConstantZero importedBlockSize)) (ArithmeticCore.V.Vojta.jump2^[k] (importedBaseBound E.importedConstantZero importedBlockSize)) :=
  ⟨baseBound_isGrowth.jump_iterate_step_bounded j, fun b => le_of_eq (by rw [← h, Function.iterate_add_apply])⟩

private theorem lift_of_jump_le {G' : ℕ → ℕ} (h : ∀ b, ArithmeticCore.V.Vojta.jump2 importedVojtaConst b ≤ G' b) : Lift importedVojtaConst G' :=
  have hLift : Lift importedVojtaConst (ArithmeticCore.V.Vojta.jump2 importedVojtaConst) :=
    IteratedLift.lift (i := 0) ⟨imported_vojta_const_is_growth, fun b => by rw [zero_add, Function.iterate_one]⟩
  ⟨imported_vojta_const_is_growth, fun b => (hLift.2 b).trans (h b)⟩

theorem jump_vojta_holdsAbove : HoldsAbove (ArithmeticCore.V.Vojta.jump2 importedVojtaConst) QuantitativeInputs := by
  intro G' h
  have hVojtaDef : importedVojtaConst = ArithmeticCore.V.Vojta.jump2^[7] (importedBaseBound E.importedConstantZero importedBlockSize) := rfl
  have hle : ∀ b, importedVojtaConst b ≤ G' b := fun b => (imported_vojta_const_is_growth.le_jump b).trans (h b)
  have hL := lift_of_jump_le h
  have hsize : Size2.BoxEstimates importedVojtaConst := box_estimates_above_vojta_const _ fun _ => le_rfl
  have hJumpSix : Size2.BoxEstimates (ArithmeticCore.V.Vojta.jump2^[6] (importedBaseBound E.importedConstantZero importedBlockSize)) := size_holds_of_iterated_lift _ _ (jump_iterate_lift 3 3 6 rfl)
  have hIteratedBound2 : QuotientHeightBound (ArithmeticCore.V.Vojta.jump2^[6] (importedBaseBound E.importedConstantZero importedBlockSize)) :=
    quot_height_bound_holds _ _ (IteratedLift.lift (i := 0) (jump_iterate_lift 1 5 6 rfl))
  have hIteratedLift : Lift (ArithmeticCore.V.Vojta.jump2^[6] (importedBaseBound E.importedConstantZero importedBlockSize)) importedVojtaConst := by
    rw [hVojtaDef]; exact IteratedLift.lift (i := 0) (jump_iterate_lift 1 6 7 rfl)
  have hquot : QuotientHeightBound importedVojtaConst := quot_height_bound_holds _ _ hIteratedLift
  have hFieldProp : Field.finiteSetHeightStatement importedVojtaConst := Field.independence_of_quotient_bounds _ _ hIteratedLift hJumpSix hIteratedBound2
  have hProp : Lang2.ImplicitDerivativeHeightBound importedVojtaConst := Lang2.implicit_derivative_height_from_quotient _ _ hIteratedLift hIteratedBound2
  have hFieldBound : Field.finiteFamilyBounds importedVojtaConst := bounded_domain_above_vojta_const _ fun _ => le_rfl
  exact ⟨box_estimates_above_vojta_const G' hle, Field.regularity_of_specialisation, bounded_domain_above_vojta_const G' hle,
    integral_bound_above_vojta_const G' hle, Field.independence_of_quotient_bounds _ _ hL hsize hquot, quot_height_bound_holds _ _ hL,
    Lang2.implicit_derivative_height_from_quotient _ _ hL hquot, Lang2.coordinate_height_reduction _ _ hL hsize hFieldBound hProp,
    ExplicitBoundsAndTwoVarietyInputs.specialised_frame_bound_of_estimates _ _ hL hsize hFieldProp vojta_base_height_bound⟩

theorem jump_iterate_lift_of_lt {i j : ℕ} (hij : i < j) :
    IteratedLift 1 (ArithmeticCore.V.Vojta.jump2^[i] importedVojtaConst) (ArithmeticCore.V.Vojta.jump2^[j] importedVojtaConst) := by
  refine ⟨imported_vojta_const_is_growth.jump_iterate_step_bounded i, fun b => ?_⟩
  rw [Function.iterate_one, ← Function.iterate_succ_apply' ArithmeticCore.V.Vojta.jump2 i importedVojtaConst]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact imported_vojta_const_is_growth.jump_iterate_mono (i + 1) d b

end ArithmeticResults.LogCotangent2
