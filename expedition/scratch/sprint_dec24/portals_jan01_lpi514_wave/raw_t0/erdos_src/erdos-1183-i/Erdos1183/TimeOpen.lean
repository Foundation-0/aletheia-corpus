import Erdos1183.TimeBack
import Erdos1183.GrowthGeometry

/-! The omitted low band can be read at its full raw price. It is
still far enough up to support all moving and projection parameters. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Time
open Design

theorem back_low : ∀ᶠ i in atTop, back i ≤ rank i/4 := by
  filter_upwards [back_small 2 (by decide),order_large.eventually (eventually_ge_atTop 4)]
    with i h hi
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  refine (Nat.mul_le_mul_right _ h).trans (le_trans ?_ (rank_lower i))
  rw [show (4:ℕ)=2^2 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem log_back : ∀ᶠ i in atTop, lg (back i) ≤ order i := by
  filter_upwards [back_small 1 (by decide)] with i hi
  rw [Nat.div_one] at hi
  exact (lg_mono hi).trans_eq (Nat.log_pow (by decide) _)

theorem back_reach : ∀ᶠ i in atTop, Reach (back i) (2^((i+1)^12)) := by
  filter_upwards [log_back,back_rank,lg_large.eventually (weak_base 1 64)] with i hb hr hl
  rw [one_mul] at hl
  change order i+1+64 ≤ lg i at hl
  apply Bits.mono (Bits.refl _)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mpr
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (lg_hi i) 12)).trans ?_
  rw [← pow_mul,show (128:ℕ)=2^7 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide)
    (show _ ≤ scaleLog (back i) by unfold scaleLog;omega)

theorem earlier_exact : ∀ᶠ i in atTop, ∀ J, i ≤ 2*J → back i ≤ exacted J := by
  filter_upwards [back_small 1 (by decide),lg_large.eventually (weak_base 2 32),
    eventually_gt_atTop 0] with i hb hh hi
  intro J hJ
  have hg : lg i ≤ lg J + 1 :=
    Nat.le_of_succ_le_succ (next_digits (by omega : 0 < J) hJ)
  change 2*(order i+1)+32 ≤ lg i at hh
  exact hb.trans (Nat.pow_le_pow_right (by decide) (by omega : order i/1 ≤ 4*lg J/5))
end Time
end
end Erdos1183.Growth
