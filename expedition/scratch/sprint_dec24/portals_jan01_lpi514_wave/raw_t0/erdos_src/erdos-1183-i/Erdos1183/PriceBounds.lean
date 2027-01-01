import Erdos1183.PriceTags
import Erdos1183.PriceFast

/-! One collection of eventually uniform scalar bounds. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule


theorem fee_tiny : ∀ᶠ i in atTop, fastFee i ≤ tiny i := by
  filter_upwards [tiny_large 1920 2] with i h
  refine le_trans ?_ h
  unfold fastFee
  nlinarith

theorem small_width : ∀ᶠ i in atTop, 3*width i ≤ budget i*i := by
  filter_upwards [rank_weak (3*8192*2) 1] with i h
  rw [pow_one] at h
  unfold width
  rw [← mul_assoc,mul_comm (budget i)]
  exact Nat.mul_le_mul_right _ (show 3*(8192*(rank i+2)) ≤ i by linarith only [h,Nat.zero_le (rank i)])

structure Priced (i : ℕ) : Prop where
  big : 2048 ≤ i
  mass : 4096*(i+1) ≤ budget i
  lower : i ≤ tiny i
  upper : trim i ≤ budget i/1024
  tags : ∀ Q, ListRoom i Q → Bits (tagPrice i Q) (tiny i)
  extra : ∀ Q, ListRoom i Q → Bits (extraTag i Q (burst i)) (3*trim i)
  ratio : 16*(channels (group i)).batches ≤ budget i
  fee : fastFee i ≤ tiny i
  full : Bits (channels (group i)).coarseLoss (budget i*i)
  root : 1024*root4 (2*i)^2 ≤ liveSave i

theorem priced_of (hr : ∀ᶠ i in atTop, 1024*root4 (2*i)^2 ≤ liveSave i) :
    ∀ᶠ i in atTop, Priced i := by
  filter_upwards [eventually_ge_atTop 2048,budget_strong 4096 1,tiny_large 1 1,
    trim_small,tag_bits,extra_bits,batch_ratio,fee_tiny,coarse_bits,small_width,hr]
    with i h ha ht hu hg he hb hf hc hw hr
  rw [one_mul,pow_one] at ht
  rw [pow_one] at ha
  rw [sampled_primes] at hb
  exact ⟨h,ha,(Nat.le_succ _).trans ht,hu,hg,he,hb,hf,hc.mono hw,hr⟩

namespace Priced
variable (v : Priced i)
include v

theorem pos : 0 < i := lt_of_lt_of_le (by decide : 0 < 2048) v.big
theorem small : tiny i ≤ trim i := tiny_trim v.pos

theorem anchor (hn : n ≤ 4*2^i) :
    Bits ((channels (group i)).anchorLoss n) (tiny i) :=
  (fast_small v.pos (Nat.le_succ _) hn).1.mono v.fee

theorem five (hn : n ≤ 4*2^i) (hl : l ≤ group i+1) :
    Bits ((channels l).fiveLoss n) (tiny i) :=
  (fast_small v.pos hl hn).2.1.mono v.fee

theorem bits_pos : 0 < bits i := by
  have := v.mass
  unfold bits
  omega

theorem room_nat : budget i ≤ 128*bits i := by
  have := v.mass
  unfold bits
  omega

end Priced
end
end Erdos1183.Growth
