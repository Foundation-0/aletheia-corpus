import Erdos1183.GrowthDesign
import Erdos1183.GrowthLadder

/-! A geometric tail for all earlier active scalar bills. This works
even for indices separated by more than a factor of two. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design

theorem large_gap : ∀ᶠ i in atTop, ∀ j, 2*i ≤ j →
    rank i+lg j+64 ≤ rank j := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (rank_dilate 1 66 1)
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 0] with i hi hp
  intro j hj
  have ht : i ≤ j/2 := by omega
  have hh := hk (j/2) (hi.trans ht) j (by omega)
  rw [pow_one] at hh
  have hu : lg j ≤ lg (j/2)+2 := by
    apply lg_le
    rw [show lg (j/2)+2+1 = lg (j/2)+1+2 by omega,pow_add]
    have := lg_hi (j/2)
    omega
  have := rank_mono ht
  omega

theorem scale_step : ∀ᶠ i in atTop, ∀ j ≥ i, rank i+64 ≤ rank j →
    scaleLog i+62 ≤ scaleLog j := by
  filter_upwards [large_gap,rank_strong 16 1,eventually_gt_atTop 0] with i hg hr hp
  rw [pow_one] at hr
  intro j hij h
  unfold scaleLog
  by_cases hj : 2*i ≤ j
  · have := hg j hj
    omega
  have ht : lg j ≤ lg i+1 :=
    Nat.le_of_succ_le_succ (next_digits hp (le_of_not_ge hj))
  omega

def fee (h : ℕ) := 1024*stretch h
def On (H i : ℕ) := H ≤ i ∧ Mark i
def invoice (H i : ℕ) := if On H i then fee i else 0

theorem fee_growth : ∀ᶠ i in atTop, ∀ j > i, Mark i → Mark j →
    fee i * 2^62 ≤ fee j := by
  filter_upwards [scale_step] with i hs
  intro j hj hi hm
  rw [fee,fee,mul_assoc,stretch,stretch,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (hs j hj.le (hi.gap hm hj)))

theorem paid_soon : ∀ᶠ i in atTop, 16384*fee i ≤ budget i := by
  filter_upwards [doubling,rank_strong 16 1,
    lg_large.eventually (eventually_ge_atTop 100)] with i hd hr hl
  rw [pow_one] at hr
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  refine le_trans ?_ ((mass_size i).1.trans hd)
  rw [fee,stretch,show (1024:ℕ) = 2^10 by decide,
    show (16384:ℕ) = 2^14 by decide,← pow_add,← pow_add,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by unfold scaleLog;omega)
end Design
end
end Erdos1183.Growth
