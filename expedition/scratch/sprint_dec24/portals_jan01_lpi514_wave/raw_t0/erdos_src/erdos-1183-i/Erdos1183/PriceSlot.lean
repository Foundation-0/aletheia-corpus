import Erdos1183.PriceScalar

/-! Geometric distinction between a coarse scalar and a fully
interpolated one. The latter has no dependence on a large radix. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Row Row.Chart Word Word.Layout.Rows
variable {M R w g z P : ℕ} {B : ℤ} {U : Layout}
namespace Window
variable (v : Window n M w)
include v

theorem lifted :
    Bits (linCost n M ^ m) ((7*w+32)*m) :=
  (v.linear.pow m).mono (Nat.mul_le_mul_right m (by omega))

theorem still :
    Bits (Slot.stillCost n M m) ((7*w+32)*m + (31*w+77)) := by
  exact v.lifted.mul ((v.scalar (Bits.one 0) (Bits.one 0)).mono (by omega))

theorem fixed (h : Bits (P/B.toNat+1) p) :
    Bits (Slot.slopeFixedCost n M m P B) ((7*w+32)*m + (3*p+31*w+77)) :=
  v.lifted.mul ((v.scalar h h).mono (by omega))

theorem coarse (h : Bits (P/B.toNat+1) p) :
    Bits (Slot.coarseCost n M m P B) ((7*w+32)*m + (3*p+31*w+77)) := by
  unfold Slot.coarseCost Slot.slopeFixedCost
  rw [← mul_assoc]
  exact v.chart.mul ((v.scalar h h).mono (by omega))

theorem triple :
    Bits (Slot.tripleCost n M m) ((7*w+32)*m + (46*w+157)) :=
  v.chart.mul ((v.scalar (slope_bits v.reach) (three_bits v.reach)).mono (by omega))

theorem pair (h : Bits R p) :
    Bits (Slot.repeatCost n M m R) ((7*w+32)*m + (2*p+40*w+169)) :=
  v.chart.mul ((v.scalar (slope_bits v.reach) (pair_bits v.reach h)).mono (by omega))
end Window
end
end Erdos1183.Growth
