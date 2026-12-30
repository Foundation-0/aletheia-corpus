import Init
open Lean.Grind Semiring CommSemiring Ring
attribute [local instance] Ring.intCast
#check intCast_zero
#check intCast_one
#check intCast_add
#check intCast_mul
#check intCast_neg
#check intCast_ofNat
#check Int.cast_ofNat
#check ofNat_add
#check AddCommGroup.add_left_inj
#check AddCommGroup.add_right_inj
#check AddCommGroup.eq_neg_of_add_eq_zero
#check AddCommGroup.neg_eq_of_add_eq_zero
#check AddCommGroup.neg_neg
#check AddCommGroup.sub_eq_zero_iff
#check AddCommGroup.neg_add_cancel
#check Field.of_mul_eq_zero
#check Field.inv_mul_cancel
#check Field.inv_ne_zero
#check Field.mul_inv_cancel
