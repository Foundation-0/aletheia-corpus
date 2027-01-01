import Erdos1183.PriceTags

/-! Uniform low and high reading envelopes. Both the depth of the
exposure and all exacted earlier periods fit below this envelope. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}

open Erdos1183.Near.Schedule


def envelope (i : ℕ) := 2^(rank i/4)

theorem budget_base : ∀ᶠ i in atTop, 2^rank i ≤ 2*budget i := by
  filter_upwards [doubling] with i h
  exact (mass_size i).1.trans h

theorem envelope_room : ∀ᶠ i in atTop, 1024*(envelope i+1)^2 * envelope i ≤ tiny i := by
  filter_upwards [budget_base,rank_strong 128 1,eventually_gt_atTop 0] with i hb hr hi
  rw [pow_one] at hr
  have ht : envelope i + 1 ≤ 2^(rank i/4+1) := by
    rw [pow_succ]
    have h := Nat.pow_pos (n := rank i/4) (by decide : 0 < (2:ℕ))
    unfold envelope
    omega
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < i^8)).mpr
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  refine le_trans ?_ hb
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)))
    (Nat.pow_le_pow_left (lg_hi i).le 8))).trans ?_
  unfold envelope
  rw [show (1024:ℕ) = 2^10 by decide,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,
    ← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem envelope_large (c d : ℕ) : ∀ᶠ i in atTop, c*(i+1)^d ≤ envelope i := by
  filter_upwards [rank_strong (4*(c+d)) 1] with i hr
  rw [pow_one] at hr
  refine (Nat.mul_le_mul (Nat.lt_two_pow_self (n := c)).le (Nat.pow_le_pow_left (lg_hi i) d)).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  linarith only [hr,Nat.zero_le (c*lg i)]
end
end Erdos1183.Growth
