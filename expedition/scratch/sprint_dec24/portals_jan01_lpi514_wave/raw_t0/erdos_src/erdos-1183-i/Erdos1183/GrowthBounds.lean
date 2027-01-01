import Erdos1183.GrowthBase
import Erdos1183.GrowthGrid

/-! All fixed log powers are negligible beside rank. Fixed powers of
rank, in turn, are negligible beside the index. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}


theorem rank_pair (x : ℕ) :
    lg x+knot (lg x) ≤ rank x ∧ rank x ≤ lg x+1+knot (lg x+1) :=
  ⟨Nat.le_add_right _ _,
    ((at_mono _).1 (lg_hi x).le).trans_eq (right _).1⟩

theorem rank_lower (x : ℕ) : 2^order x ≤ rank x :=
  (knot_size _).1.trans ((Nat.le_add_left _ _).trans (rank_pair x).1)

theorem base_le : ∀ᶠ n in atTop, n+1 ≤ 2^quart n := by
  simpa only [one_mul,pow_one] using strong_base 1 1

theorem rank_upper : ∀ᶠ x in atTop, rank x ≤ 2^(order x+3) := by
  filter_upwards [lg_large.eventually base_le,lg_large.eventually step_upper] with x h hh
  have hk := (knot_size (lg x)).2
  have hd := delta_sum (lg x)
  have hp := (rank_pair x).2
  unfold order
  rw [pow_add]
  rw [pow_succ'] at hh hk
  omega

theorem rank_digits : ∀ᶠ x in atTop, lg (rank x) ≤ order x+3 := by
  filter_upwards [rank_upper] with x h
  exact (lg_mono h).trans_eq (Nat.log_pow (by decide) _)

theorem rank_strong (c d : ℕ) :
    ∀ᶠ x in atTop, c*(lg x+1)^d ≤ rank x := by
  filter_upwards [lg_large.eventually (strong_base c d)] with x h
  exact h.trans (rank_lower x)

theorem rank_weak (c d : ℕ) :
    ∀ᶠ x in atTop, c*(rank x+1)^d ≤ x := by
  filter_upwards [lg_large.eventually (base_powers c d),rank_upper,eventually_gt_atTop 0] with x h hr hx
  have he : rank x+1 ≤ 2^(order x+4) := by
    have : 0 < 2^(order x+3) := by positivity
    rw [show order x+4 = order x+3+1 by omega,pow_succ]
    omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)).trans (h.trans (lg_lo hx))

theorem rank_large : Tendsto rank atTop atTop := by
  apply tendsto_atTop.2
  intro k
  simpa using rank_strong k 0

theorem mass_large : Tendsto mass atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [rank_large.eventually (eventually_ge_atTop k)] with x hx
  exact hx.trans ((Nat.lt_two_pow_self).le.trans (mass_size x).1)

theorem mass_strong (c d : ℕ) : ∀ᶠ x in atTop, c*(x+1)^d ≤ mass x := by
  filter_upwards [rank_strong (c+d) 1] with x h
  have h1 : x+1 ≤ 2^(lg x+1) := lg_hi x
  refine (Nat.mul_le_mul (Nat.lt_two_pow_self (n := c)).le (Nat.pow_le_pow_left h1 d)).trans ?_
  rw [← pow_mul,← pow_add]
  refine (Nat.pow_le_pow_right (by decide) ?_).trans (mass_size x).1
  rw [pow_one] at h
  linarith only [h,Nat.zero_le (c*lg x)]

end
end Erdos1183.Growth
