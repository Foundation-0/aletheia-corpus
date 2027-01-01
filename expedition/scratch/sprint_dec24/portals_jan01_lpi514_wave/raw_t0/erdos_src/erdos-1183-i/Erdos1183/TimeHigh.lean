import Erdos1183.TimePrefix
import Erdos1183.PriceSize

/-! Numerical range of all tests before the last local record.
The moment order is a common power of two for each actual gate. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Time

theorem horizon_ge (i : ℕ) : i ≤ horizon i :=
  Nat.le_mul_of_pos_right _ (by positivity : 0 < (rank i+1)^30)

theorem future_small : ∀ᶠ i in atTop, 100*lg (horizon i) ≤ 101*lg i := by
  filter_upwards [rank_tiny 1 30 100 (by decide)] with i h
  rw [one_mul] at h
  have hh := (Nat.pow_le_pow_left (show rank i+1 ≤ rank i+3 by omega) 30).trans h
  have hv : horizon i < 2^(lg i+1)*2^(lg i/100) := by
    exact (Nat.mul_le_mul_left i hh).trans_lt
      (Nat.mul_lt_mul_of_pos_right (lg_hi i) (by positivity))
  rw [← pow_add,add_right_comm (lg i) 1] at hv
  have := lg_le hv
  omega

theorem exact_mono : Monotone exacted := by
  intro i j h
  exact Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ (lg_mono h)))

theorem slab_mono : Monotone slab := fun _ _ h =>
  Nat.add_le_add_right (front_mono (Nat.mul_le_mul_left _ h)) _

theorem height_upper : ∀ᶠ i in atTop, slab (horizon i) ≤ 2^(rank i/8) := by
  filter_upwards [rank_stable 31 2,rank_large.eventually (eventually_ge_atTop 256)] with i ht hr
  have hh : 2*horizon i ≤ i*(rank i+1)^31 := by
    rw [pow_succ,← mul_assoc,← show horizon i = i*(rank i+1)^30 from rfl,mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have he := ht _ ((horizon_ge i).trans (by omega : horizon i ≤ 2*horizon i)) hh
  have hl : rank (2*horizon i)/16 + 4 ≤ rank i/8 := by omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) hl)
  rw [pow_add]
  unfold slab front
  have := Nat.pow_pos (n := rank (2*horizon i)/16) (by decide : 0 < (2:ℕ))
  omega

private theorem reserve_size (hi : 0 < i) (hr : 64*(lg i+1) ≤ r) (hb : 2^r ≤ 2*b)
    (hs : s ≤ 2^(r/8)) : (32*s+1)*32 ≤ b/i^16 := by
  have h₂ : (32*s+1)*32 ≤ 2^11*2^(r/8) := by
    have ht : 1 ≤ 2^(r/8) := Nat.pow_pos (by decide)
    omega
  have hs' := ((Bits.refl 11).mul (Bits.refl (r/8))).sub h₂
  have hi' : Bits i (lg i+1) := (lg_hi i).le
  have hc := (Bits.refl 1).mul (hs'.mul (hi'.pow 16))
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < i^16)).mpr
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  exact (hc.mono (by omega : 1+(11+r/8+(lg i+1)*16) ≤ r)).le.trans hb

theorem order_room : ∀ᶠ i in atTop, ∀ t ≤ horizon i, ListRoom i (moment t) := by
  filter_upwards [height_upper,rank_strong 64 1,budget_base,eventually_gt_atTop 0] with i hu hr hb hi
  rw [pow_one] at hr
  intro t ht
  have hs : Bits (moment t) (32*slab t) := Bits.refl _
  exact ((hs.succ.pow 32).mono (reserve_size hi hr hb ((slab_mono ht).trans hu))).le
end Time
end
end Erdos1183.Growth
