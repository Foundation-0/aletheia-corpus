/- Reading edition
Derives a plane model height estimate from effective Shafarevich, proves the
shifted Ackermann function computable and bounds degrees and local log norms.
-/

import P.SurfaceInequalities.B.BmyMainConsequences
import P.Vojta.C.CoreIngredientBundleAssembly
import P.Vojta.P.PrimaryInputsAndAuxiliaryBounds
import P.Vojta.C.ComputableCurveModelBounds
import P.Vojta.C.ComplexPointsOfPrimeIdeals

namespace ArithmeticCore.Vojta

open Module NumberField SmoothCurveData

theorem plane_model_height_bound_of_small_model {A : ℕ → ℕ} (h : SmallModel2 A) : PlaneModelHeightBound2 A := fun F _ _ C S a two good ha => by
  obtain ⟨z, G, top, hGPos, zero, le, small⟩ := h F C S two good
  refine ⟨z, G, hGPos, ⟨top, hGPos.ne_zero, zero, le⟩, le_trans ?_ (upper_bound2 S ha ha)⟩
  have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  simp only [StatementData.ht, ← Finset.sum_div, FrobeniusProjectiveFiltration.conductorSize2] at small
  rw [div_le_iff₀ (by positivity)] at small
  refine small.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (div_le_self this one)) le_rfl) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_)
  unfold bound
  ring

theorem computable_ack_twenty_eight_shift : Computable fun b => ack 28 (b + 5) :=
  computable₂_ack.comp (Computable.const 28) (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 5))

end ArithmeticCore.Vojta

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Inputs

theorem effective_bounds_of_inputs : CombinedExplicitBoundsForm ∧ EffectiveDegreeDifferenceBounds ∧ EffectiveLocalLogNormBound :=
  Vojta.definability_and_height_statements.combinedExplicitBounds Vojta.jump_iterate_property scheme_inputs_hold change (EquivariantFiltrationPair.dualising_smoothness_reduction_holds final_consequence.2.2.1 final_consequence.2.2.2.1 final_consequence.2.2.2.2) reduction_index_support_vanishing
    hasBasicBound.log_differential_dependence ((Vojta.plane_model_height_bound_of_small_model SmoothCurveData.importedSmallModelProof).to_uniform_model_bound Vojta.computable_ack_twenty_eight_shift) _ TangentBounds.explicit_inequalities_hold.1
    TangentBounds.explicit_inequalities_hold.2.1

theorem combinedExplicitBounds : CombinedExplicitBoundsForm := effective_bounds_of_inputs.1

theorem effective_degree_difference_bounds : EffectiveDegreeDifferenceBounds := effective_bounds_of_inputs.2.1

theorem effective_local_log_norm_bound : EffectiveLocalLogNormBound := effective_bounds_of_inputs.2.2

end ArithmeticCore.BogomolovMiyaokaYauTheory
