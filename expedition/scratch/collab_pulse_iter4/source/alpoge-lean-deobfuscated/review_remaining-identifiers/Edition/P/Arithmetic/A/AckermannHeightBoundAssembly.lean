/- Reading edition
Combines projective height properties, ordered level estimates, and a lifting implication
to obtain specialisation and domain bounds with explicit Ackermann indices and the lifted
conclusion.
-/

import P.Arithmetic.P.ProjectiveHeightBoundsForSpecializations
import P.Arithmetic.A.AckermannProjectiveHeightBounds

namespace ArithmeticCore.DoubleExpInput

open V.Vojta HeightTransfer2 EffectiveSectionBounds

theorem specialization_and_family_bounds_of_lift (mono : ProjectiveHeights2.BasicProperties2) {m : ℕ} (hm : 16 ≤ m) (levels : OrderedLevels fun n => n * 2 ^ 2 ^ (n + 12))
    {P : (ℕ → ℕ) → Prop} (step : ∀ G G', Lift G G' → finiteFamilyBounds G → P G') :
    (SpecializationHeightBound2 fun g => ack (m + 3) (g + 5)) ∧ (finiteFamilyBounds fun g => ack (m + 5) (g + 5)) ∧
      P fun g => ack (m + 5) (g + 5) := by
  have k := ProjectiveHeights2.ack_five_iterates_jump_condition hm
  have k' := ProjectiveHeights2.ack_five_iterates_jump_condition (hm.trans m.le_succ)
  have hK' : Good (ack (m + 1))^[5] := ack_iterate_isGrowthFunction (by omega)
  have up : ∀ b, jump2 (ack m)^[5] b ≤ (ack (m + 1))^[5] b := amplify_growth_le_ack_succ_iterate (by omega) fun _ => le_rfl
  have top : ∀ b, jump2 (jump2 (jump2 (ack (m + 1))^[5])) b ≤ ack (m + 5) (b + 5) := fun b =>
    (amplify_growth_le_ack_succ_iterate (by omega) (amplify_growth_le_ack_succ_iterate (by omega) (amplify_growth_le_ack_succ_iterate (m := m + 1) (by omega) fun _ => le_rfl)) b).trans
      (ProjectiveHeights2.iterate_ack_five_le_ack_succ _ b)
  have two := ProjectiveHeights2.double_jump_ack_iterates_le (m := m) (by omega)
  have le := ProjectiveHeights2.section_bound_above_ack_jump mono hm
  have mid := hK'.iterate_le_of_le_ninety_nine (i := 2) (by norm_num)
  generalize jump2 (ack m)^[5] = G at *
  generalize (ack (m + 1))^[5] = K at *
  have hG := k.good
  have hGAtOne := hG.holds_above_succ_of_lift 1 fun _ h => specialization_bound_of_projective_level levels (fun n hn => Nat.mul_pos hn (Nat.two_pow_pos _))
    (fun n => hG.up (hG.val_prod_le_add (hG.le_growth_iterate 5 n) (hG.two_pow_le_growth (hG.two_pow_le_growth (hG.val_add_le (hG.le_growth_iterate 2 n)
      (le_trans (by norm_num) (hG.thousand_le_iterate n)))))) (by norm_num)) h (le.at hG 1)
  have hH := k'.good.jump2
  have hHAtZero := hH.holds_above_succ_of_lift 0 fun _ h => bounded_specialisation_domain_of_lift k'.good k'.good.le_jump h k'.additionLawsExistIff k'.sectionFamily_exists
    (hGAtOne _ fun b => (hG.1.iterate_le_of_le up _ b).trans (mid b))
  exact ⟨hGAtOne.next hG (by norm_num) _ two, hHAtZero.next hH (by norm_num) _ top,
    (hH.holds_above_succ_of_lift 1 fun _ h => step _ _ h (hHAtZero.at hH 1)).next hH (by norm_num) _ top⟩

end ArithmeticCore.DoubleExpInput
