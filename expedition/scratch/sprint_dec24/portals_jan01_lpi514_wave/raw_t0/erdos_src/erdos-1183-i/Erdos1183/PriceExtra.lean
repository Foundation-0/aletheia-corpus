import Erdos1183.PriceItem

/-! The only large payment remaining below the step is per active
slot. Each active slot pays for at most three scalar bin indices. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a c d e h i j k l m n p q r s t x y : ℕ}

open Row Row.Chart Word Word.Layout.Rows
variable {M R w g z P : ℕ} {B : ℤ} {U : Layout}

structure Bins (U : Layout) (j p : ℕ) : Prop where
  factor : U.P j ≠ 1 → Bits (U.slot j).factor p
  count : U.P j ≠ 1 → Bits (U.P j/((U.slot j).B:ℤ).toNat+1) p

namespace Window
variable (v : Window n M z) (u : Item U a e j z) (b : Bins U j p)
include v u b

theorem overhead_bits :
    Bits (overhead U e j n M) (allowance z+3*p) := by
  have := linear_room u.dim
  exact (v.digit.mul ((active_bits (U := U) (j := j)
    (fun h => v.carry.mul (v.fixed (P := U.P j) (B := (U.slot j).B) (m := (U.slot j).m) (b.count h)))).mul
      (v.exact_bits u))).mono (by omega)

theorem pairFee :
    Bits (pairCost U e j n M) (allowance z+3*p) := by
  have := linear_room u.dim
  exact (v.again.mul ((active_bits (U := U) (j := j)
    (fun h => v.carry.mul (v.pair (m := (U.slot j).m) (b.factor h)))).mul
      (v.exact_bits u))).mono (by omega)

theorem secondFee :
    Bits (secondCost U e j n M) (allowance z+3*p) := by
  have := linear_room u.dim
  exact (v.again.mul ((active_bits (U := U) (j := j)
    (fun h => v.carry.mul (v.coarse (P := U.P j) (B := (U.slot j).B) (m := (U.slot j).m) (b.count h)))).mul
      (v.exact_bits u))).mono (by omega)
end Window
end
end Erdos1183.Growth
