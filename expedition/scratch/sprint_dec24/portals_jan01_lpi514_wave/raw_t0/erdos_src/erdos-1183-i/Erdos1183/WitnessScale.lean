import Erdos1183.TimeTests
import Erdos1183.WordAssign

/-! Separation of the geometric and local-error scales. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design
open Slot Word

theorem tiny_stretch (c : ℕ) : ∀ᶠ i in atTop, c*tiny i ≤ stretch i := by
  filter_upwards [lg_large.eventually (eventually_ge_atTop (c+20)),
    eventually_gt_atTop 0] with i h hi
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < i^8)
  rw [mul_assoc]
  have he := (mass_mono (base_le_self hi)).trans (mass_size i).2.le
  refine (Nat.mul_le_mul (Nat.lt_two_pow_self (n := c)).le
    ((Nat.div_mul_le_self (budget i) (i^8)).trans he)).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lg_lo hi) 8))
  rw [stretch,← pow_add,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold scaleLog;omega)

theorem payment_low : ∀ᶠ i in atTop, allowance (envelope i)*envelope i ≤ tiny i ∧
    2*(envelope i+1) ≤ tiny i := by
  filter_upwards [envelope_room] with i h
  have he : 1 ≤ envelope i := Nat.pow_pos (by decide)
  refine ⟨h,le_trans ?_ h⟩
  exact (Nat.mul_le_mul (by decide : 2 ≤ 1024)
    (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans (Nat.le_mul_of_pos_right _ he)

theorem variation_small {H : ℕ} (v : Kit H) :
    ∀ᶠ i in atTop, ∀ a, 8*(4*(v.book.variation a i+1)) ≤ 128*stretch i := by
  filter_upwards [stretch_large 128 2] with i h
  intro a
  have hm : v.book.variation a i ≤ (i+1)*(8*i+20) := by
    have hu : (Icc a i).card ≤ i+1 := by rw [Nat.card_Icc];omega
    exact (sum_le_card_nsmul _ _ _ (fun j hj => Nat.add_le_add_right
      (Nat.mul_le_mul_left 8 ((v.dimension_bound j).trans (mem_Icc.mp hj).2)) _)).trans
      (Nat.mul_le_mul_right _ hu)
  nlinarith only [hm,h,Nat.zero_le i,Nat.zero_le (i^2)]
end Design
end
end Erdos1183.Growth
