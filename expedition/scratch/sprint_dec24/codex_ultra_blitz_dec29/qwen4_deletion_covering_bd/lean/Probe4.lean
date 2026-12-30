import Init

#check Nat.testBit
#check Nat.testBit_eq_true_of_lt
-- search for testBit lemmas by trying some names
#check Nat.testBit_zero
#check Nat.testBit_succ
#check Nat.testBit_add_one
#check Nat.testBit_two_pow
#check Nat.testBit_shiftRight
#check Nat.testBit_mod_two

-- What is testBit definitionally?
#eval Nat.testBit 5 0
#eval Nat.testBit 5 1
#eval Nat.testBit 5 2
#eval Nat.testBit 5 3
#print Nat.testBit
