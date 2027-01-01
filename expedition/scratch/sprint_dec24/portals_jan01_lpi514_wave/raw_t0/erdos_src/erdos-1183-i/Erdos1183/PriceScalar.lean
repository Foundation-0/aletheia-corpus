import Erdos1183.PriceMoment

/-! The per-slot polynomial loss is linear in dimension in bits. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Row Row.Chart Word Word.Layout.Rows
variable {M R w g z P : ℕ} {B : ℤ} {U : Layout}

structure Window (n M w : ℕ) : Prop where
  len : Bits n w
  reach : Bits M w

namespace Window
variable (v : Window n M w)
include v

theorem linear : Bits (linCost n M) (6*w+12) :=
  (bin_bits v.len v.reach 2).mono (by omega)

theorem quad : Bits (quadCost n M) (25*w+65) :=
  (bin_bits v.len ((Bits.nat 2).mul (v.reach.pow 2)) 5).mono (by omega)

theorem carry : Bits (carryCost n M) (6*w+6) :=
  (moment_bits v.len v.reach ((Bits.nat 2).mul v.reach) 2).mono (by omega)

theorem digit : Bits (digitCost n M) (12*w+18) :=
  (v.carry.mul v.linear).mono (by omega)

theorem again : Bits (againCost n M) (13*w+38) :=
  (v.carry.mul ((slope_bits v.reach).mul v.linear)).mono (by omega)

theorem scalar (ha : Bits a p) (hb : Bits b q) :
    Bits (scalarCost n M a b) (p+2*q+31*w+77) :=
  (ha.mul (hb.mul (hb.mul (v.linear.mul v.quad)))).mono (by omega)

theorem chart :
    Bits (slopeCost M ^ m * linCost n M ^ m) ((7*w+32)*m) := by
  refine (((slope_bits v.reach).pow m).mul (v.linear.pow m)).mono ?_
  rw [← add_mul,show w+20+(6*w+12)=7*w+32 by omega]
end Window
end
end Erdos1183.Growth
