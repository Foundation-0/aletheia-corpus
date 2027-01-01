import Erdos1183.PriceSlot

/-! One common quadratic allowance in the small parameter Z. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t x y : ℕ}

open Row Row.Chart Word Word.Layout.Rows
variable {M R w g z P : ℕ} {B : ℤ} {U : Layout}

def allowance (z : ℕ) := 1024*(z+1)^2

theorem active_bits {c : ℕ} (h : U.P j ≠ 1 → Bits c b) :
    Bits (active U j c) b := by
  rw [active]
  split
  · exact Bits.one _
  · exact h ‹_›

structure Item (U : Layout) (a e j z : ℕ) : Prop where
  raw : j < a → Bits (U.R j) z
  exact : j < e → Bits (U.P j) z
  dim : (U.slot j).m ≤ z

theorem linear_room (h : m ≤ z) :
    (7*z+32)*m + 128*z+256 ≤ allowance z := by
  have := Nat.mul_le_mul_left (7*z+32) h
  unfold allowance
  nlinarith

namespace Window
variable (v : Window n M z) (u : Item U a e j z)
include v u

theorem exact_bits :
    Bits (exactCost U e j n M) (14*z+18) := by
  rw [exactCost]
  split
  · rename_i h
    exact (((u.exact h).mul (u.exact h)).mul v.digit).mono (by omega)
  · exact Bits.one _

theorem low_bits (h : a ≤ e) (hj : j < a) :
    Bits (lowCost U j n M) (allowance z) := by
  have hp := u.exact (hj.trans_le h)
  have hh := linear_room (Nat.zero_le z)
  rw [mul_zero] at hh
  exact (((u.raw hj).mul v.digit).mul ((hp.mul hp).mul v.digit)).mono (by omega)

theorem high_bits :
    Bits (aboveCost U e j n M) (allowance z) := by
  have := linear_room u.dim
  exact (v.digit.mul ((active_bits (U := U) (j := j)
    (fun _ => v.carry.mul (v.still (m := (U.slot j).m)))).mul (v.exact_bits u))).mono (by omega)

theorem interpolate :
    Bits (jointCost U e j n M) (allowance z) := by
  have := linear_room u.dim
  exact (v.again.mul ((active_bits (U := U) (j := j)
    (fun _ => v.carry.mul (v.triple (m := (U.slot j).m)))).mul (v.exact_bits u))).mono (by omega)
end Window
end
end Erdos1183.Growth
