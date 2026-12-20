prelude
import Circle
open Lean.Grind Std
attribute [local instance] Semiring.natCast
variable {K : Type} [CommRing K]
def pcast (p : Nat) : K := p
#check OrderedRing.mul_lt_mul_of_pos_left
#check OrderedRing.mul_le_mul_of_nonneg_right
#check Rat.neg_mul
#check Nat.Prime
