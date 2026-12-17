/- Reading edition
Combines growth estimates to bound the reduction height error by Ackermann level 23 and
the depth index by level 9 under the stated hypotheses.
-/

import P.Arithmetic.R.ReductionHeightBoundsFromGrowthJumpsPart2
import P.Arithmetic.E.ExplicitAckermannHeightAndDepthBoundsPart2
import P.Vojta.E.ExplicitAtlasBoundConclusionsPart2
import P.Vojta.E.EulerIdentityForMissingBlocks
import P.Vojta.H.HeightBoundForQuotientRepresentations
import P.Vojta.F.FrameHeightErrorAbsorption
import P.Vojta.N.NonvanishingOfBlockHomogenization
import P.Vojta.T.TangentExtensionByQuotientEquations
import P.Arithmetic.F.FinalBoundStageAssembly
import P.Arithmetic.W.WeightedMatrixHeightMonotonicity

namespace ArithmeticCore.Effective.TwoPoleHeights
open ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.VectorFiltrationSystem ArithmeticCore.AbelianHeights2.CyclotomicSpecialization ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.Effective.TranscendenceBasisAlgSize ArithmeticCore.Effective.EffectiveHeightBounds3 PeriodLatticeRealization

theorem tangent_place_sum_bound_mono {e e' : ℕ → ℕ} (h : DegreeBoundStatement e e) (le : ∀ g, e g ≤ e' g) : DegreeBoundStatement e' e' :=
  fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ h₃ x v h₄ => (h g σ ν ρ h₁ h₂ F h₃ x v h₄).imp
    (fun ⟨H, h₀, hB, hH⟩ => ⟨H, h₀, ⟨hB.1.trans (le g), hB.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, hH⟩)
    fun k a b ha hb => (k a b ha hb).trans (add_le_add le_rfl (Nat.cast_le.2 (le g)))

theorem arithmeticTowerBound_le_iterate {K : ℕ → ℕ} (h : Good K) (g : ℕ) : V.AtlasAssembly.arithmeticTowerBound g ≤ K^[99 ^ 1] g :=
  have a : 10 ^ 8 * (g + 1) ^ 3 ≤ K^[5] g := h.val_prod_le_add (h.up ((by norm_num : 10 ^ 8 ≤ 10 ^ 9).trans (h.billion_le_growth_iterate_three g))
    (by omega)) (h.twice_pow_le (h.val_add_le (h.le_growth_iterate 2 g) (le_iterate_of_le_thousand h (by omega) le_rfl))
      (le_iterate_of_le_thousand h (by omega) (by omega)))
  h.up (h.two_pow_le_growth (h.two_pow_le_growth (h.two_pow_le_growth (h.two_pow_le_growth (h.two_pow_le_growth a))))) (by omega)

theorem shifted_dimension_bounds_above_jump {K : ℕ → ℕ} (h : Good K) : HoldsAbove (jump2 K) ShiftedDimensionBounds := fun G hG =>
  have L : ∀ i, Lift K^[99 ^ i] K^[99 ^ (i + 1)] := fun i => h.lift_of_iterate_bound i fun _ => le_rfl
  ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds.height_reduction_of_monotone ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds.matrix_height_bound_mono V.CenteredGaussianCombinations.coordinate_zero_of_missing_block _ _
    (h.lift_of_iterate_bound 2 fun b => (h.iterate_le_of_le_ninety_nine (by norm_num) b).trans (hG b))
    (Compatibility.quotient_tangent_bound_of_lift _ _ (L 1) (quot_height_bound_holds _ _ (L 0)) (tangent_place_sum_bound_mono V.AtlasAssembly.explicit_tangent_and_radical_bounds.1 (arithmeticTowerBound_le_iterate h)))
    (ExplicitBoundsAndTwoVarietyInputs.frame_height_bound_of_lift _ _ (L 1)) (ExplicitBoundsAndTwoVarietyInputs.system_exceptional_of_boundary _ _ (L 1))

theorem ack_add_five_le_iterate_ack_succ {m : ℕ} (hm : 4 ≤ m) (t : ℕ) : ack m (t + 5) ≤ (ack (m + 1))^[5] t :=
  have h := isGrowthFunction_ack_iterate hm
  iterate_le_ack_succ_fivefold hm (unary_iterate_bound_of_le h (fun t => Function.id_le_iterate_of_id_le (fun s => (lt_ack_right m s).le) 4 (ack m t))
    (h.val_add_le (h.le_growth_iterate 2 t) (le_iterate_of_le_thousand h (by omega) le_rfl))) (by omega)

theorem rational_pair_above_ack_thirteen : RationalPairAbove (ack 13)^[5] := by
  have h := isGrowthFunction_ack_iterate (show 4 ≤ 12 by omega)
  have hAckBound : ∀ {F : ℕ → ℕ} {m : ℕ} (b : ℕ), m ≤ 12 → (∀ t, F t ≤ (ack m)^[5] t) → UnaryIterateBound (ack 12)^[5] b 4 F :=
    fun b hm hF _ _ hx => h.up (unary_iterate_bound_of_le h (fun t => (hF t).trans (ack_iterate_mono_level hm 5 t)) hx) (by omega)
  have le : ∀ {t b : ℕ}, t ≤ b → t ≤ ((ack 12)^[5])^[0] b := id
  refine ⟨isGrowthFunction_ack_iterate (by omega), fun G hG => shifted_dimension_bounds_above_jump h G fun b =>
    (amplify_growth_le_ack_succ_iterate (by omega) (fun _ => le_rfl) b).trans
      (hG b), fun b => (six_jumps_le_ack_ten_iterate b).trans (ack_iterate_mono_level (by omega) 5 b), fun i j k => ?_, fun g n M => ?_,
    fun i j k => ?_⟩
  · exact iterate_le_ack_succ_fivefold (by omega) (section_bound_le_iterate_3110 h (hAckBound _ (by omega) explicit_upper_bound)
      (hAckBound _ (by omega) six_jumps_le_ack_ten_iterate)
      (hAckBound _ (by omega) (amplify_growth_le_ack_succ_iterate (m := 11) (by omega) (amplify_growth_le_ack_succ_iterate (by omega) six_jumps_le_ack_ten_iterate)))
      (hAckBound _ (by omega) six_jumps_le_ack_ten_iterate) (le (by omega)) (le (by omega)) (le (by omega))) (by omega)
  · exact iterate_le_ack_succ_fivefold (by omega) (frame_bound_le_iterate h (n := 2 + 1) (h.up (le (by omega)) (by omega))
      (h.up (le (by omega)) (by omega))
      (h.val_add_le (h.up (le (by omega)) (by omega)) (le_iterate_of_le_thousand h (by omega) le_rfl))) (by omega)
  · exact iterate_le_ack_succ_fivefold (by omega) (relation_tower_sum_le_iterate h (fun _ _ _ hx hy => h.up (relation_slope_le_iterate h hx hy) (by omega))
      (le (by omega))) (by omega)

theorem jump_iterate_le_ack {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (i b : ℕ) :
    jump2^[i] G b ≤ (ack (m + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih => rw [Function.iterate_succ_apply']; exact amplify_growth_le_ack_succ_iterate (m := m + i) (by omega) ih b

theorem height_bound_ack_twenty_three (S : VectorFiltrationSystem.ThetaHeightReductionSteps) {M₃ : ℕ → ℕ → ℕ}
    (hA : SeparationWithHeights M₃) : thetaHeightDiscriminantBound2 (reductionDepthIndex M₃) fun g n M d => ack 23 (g + n + M + d + 5) := fun g n => by
  have h := height_bound_of_nine_jumps rational_pair_above_ack_thirteen S hA g n
  refine ⟨h.1, fun M hM hd τ hτ L _ _ i y hy => (h.2 M hM hd τ hτ L i y hy).trans (add_le_add le_rfl (Nat.cast_le.2 ?_))⟩
  beta_reduce
  rw [Nat.add_comm _ 5]
  exact (jump_iterate_le_ack (m := 16) (by omega) (jump_iterate_le_ack (m := 13) (by omega) (fun _ => le_rfl) 3) 6 _).trans
    (iterate_ack_le_ack_succ 22 5 _)

theorem reduction_depth_le_iterate {H : ℕ → ℕ} (h : Good H) {M₃ : ℕ → ℕ → ℕ} (hM : ∀ g n, M₃ g n ≤ H (g + n)) (g n : ℕ) :
    reductionDepthIndex M₃ g n ≤ H^[2000] (g + n) := by
  have m : ∀ {k x y : ℕ}, x ≤ H^[k] (g + n) → y ≤ H^[k] (g + n) → M₃ x y ≤ H^[k + 1 + 1] (g + n) := fun hx hy =>
    (hM _ _).trans (h.growth_le_step (h.val_add_le hx hy))
  have hg : max g 2 ≤ H^[2] (g + n) := max_le (h.up (i := 0) (Nat.le_add_right g n) (by omega))
    (le_iterate_of_le_thousand h (by omega) le_rfl)
  have hn : n ≤ H^[0] (g + n) := Nat.le_add_left n g
  unfold reductionDepthIndex VectorFiltrationSystem.depthIndex auxDegree2 goodConditionParameter
  generalize max g 2 = k at hg
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact le_iterate_of_le_thousand h (by decide) (by omega) | apply m
    | apply depth_binary_factor_le_iterate h | apply depth_modulus_le_iterate h | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le

theorem reduction_depth_le_ack_nine {M₃ : ℕ → ℕ → ℕ} (hM : ∀ g n, M₃ g n ≤ ack 6 (g + n + 5)) (g n : ℕ) :
    reductionDepthIndex M₃ g n ≤ ack 9 (g + n + 5) := by
  rw [Nat.add_comm _ 5]
  exact (iterate_le_ack_succ_fivefold (m := 7) (by omega) (reduction_depth_le_iterate (isGrowthFunction_ack_iterate (by omega))
    (fun g n => (hM g n).trans (ack_add_five_le_iterate_ack_succ (m := 6) (by omega) _)) g n) (by omega)).trans (iterate_ack_le_ack_succ 8 5 _)

end ArithmeticCore.Effective.TwoPoleHeights
