import Erdos1183.GrowthSpace

/-! One common integral range for every geometric test at a slot. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design
variable {M N Z : ℕ}

def leash (h : ℕ) := stretch h/64

theorem strict_size (hn : Bits n k) (hk : k < stretch h) : n < size h :=
  hn.le.trans_lt (Nat.pow_lt_pow_right (by decide) hk)

namespace Space
variable (v : Space h)
include v

theorem four (hm : Bits M (leash h)) : 4*M < size h := by
  have := v.stretch_big
  exact strict_size ((Bits.nat _).mul hm) (by unfold leash;omega)

theorem short (hm : Bits M (leash h)) : M+1 < size h := by
  have := v.stretch_big
  exact strict_size hm.succ (by unfold leash;omega)

theorem quartic (hm : Bits M (leash h)) : 12*M^4 < size h := by
  have := v.stretch_big
  exact strict_size ((Bits.nat _).mul (hm.pow _)) (by unfold leash;omega)

theorem high (hm : Bits M (leash h)) (hn : Bits N (leash h)) :
    64*N^2*(M+1) ≤ size h := by
  have := v.stretch_big
  exact (strict_size (((Bits.nat _).mul (hn.pow _)).mul hm.succ)
    (by unfold leash;omega)).le

theorem sharp (hm : Bits M (leash h)) (hz : Bits Z (leash h)) :
    6*M^2*(1+2*M*Z) < size h := by
  have := v.stretch_big
  have ht := ((Bits.nat 2).mul hm).mul hz
  exact strict_size (((Bits.nat _).mul (hm.pow _)).mul ((Bits.one _).add ht))
    (by unfold leash;omega)

theorem wide (hm : Bits M (leash h)) : 3*M*cell h ≤ broad h := by
  have ht : 3*M ≤ size h := le_trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4)) (v.four hm).le
  refine (Nat.mul_le_mul ht v.cell_small).trans ?_
  rw [← sq]
  exact Nat.pow_le_pow_right (size_pos h) (by decide : 2 ≤ 3)
end Space
end Design
end
end Erdos1183.Growth
