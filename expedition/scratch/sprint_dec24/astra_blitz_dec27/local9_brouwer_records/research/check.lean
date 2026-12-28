import Init
#print axioms Nat.testBit_and
#print axioms Nat.testBit_shiftLeft
#print axioms Nat.testBit_shiftRight
#print axioms Nat.testBit_or
#print axioms Nat.testBit_xor
#check Nat.testBit_shiftLeft
#check Nat.testBit_shiftRight
#check Nat.testBit_two_pow
#check Nat.testBit_zero
#check Nat.testBit_mul_pow_two
#check Nat.testBit_mod_two_pow
#check Nat.testBit_shiftLeft_eq
#check Nat.testBit_two_pow_sub_one
#check Nat.testBit_lt_two_pow
#check Nat.testBit_add
#check Nat.testBit_eq_false_of_lt
#check Nat.testBit_succ
#check Nat.testBit_zero_eq
#check Nat.testBit_zero_one
#check Nat.shiftLeft_eq
#check Nat.mul_add_mod
#check Nat.mod_eq_of_lt
#check Nat.pow_lt_pow_right
#check Nat.add_sub_of_le
#check Nat.one_shiftLeft
#check Nat.testBit_eq_decide_div_mod_eq
#check Bool.toNat
#print axioms Nat.add_comm
#print axioms Nat.mul_add
theorem demo (x y : Nat) (h : x + 1 ≤ y) : x < y := by omega
#print axioms demo
