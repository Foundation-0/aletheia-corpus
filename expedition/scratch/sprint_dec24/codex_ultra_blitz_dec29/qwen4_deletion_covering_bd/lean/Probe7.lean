import Init

#check Nat.exists_eq_succ_of_ne_zero
#check Nat.sub_add_cancel
#check Nat.exists_eq_add_of_le
#check Nat.le_of_lt
#check Nat.lt_of_le_of_ne
#check Nat.eq_zero_or_eq_succ_pred
#check Nat.testBit_lor
#check Nat.testBit_land
#check Nat.lor_eq_true
#check Nat.testBit_one
#check Nat.one_shiftLeft
#check Nat.shiftLeft_eq
#check Nat.testBit_shiftLeft
-- Check: testBit (a ||| b) i = (testBit a i || testBit b i)?
#eval Nat.testBit (0b101 ||| 0b010) 0
#eval Nat.testBit (0b101 ||| 0b010) 1
#eval Nat.testBit (0b101 ||| 0b010) 2
-- testBit (1 <<< i) j
example : Nat.testBit (1 <<< 3) 3 = true := by decide
example : Nat.testBit (1 <<< 3) 2 = false := by decide
example : Nat.testBit (1 <<< 3) 4 = false := by decide
-- Is there a lemma?
#check Nat.testBit_shiftLeft
#check Nat.shiftLeft_testBit
