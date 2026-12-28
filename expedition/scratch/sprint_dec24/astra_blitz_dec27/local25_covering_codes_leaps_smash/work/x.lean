import Init
set_option linter.unusedSimpArgs false
theorem test (a b c : Nat) : a+b+c=b+c+a := by
 simp only [-eq_self, Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
#print axioms test
#print test
#check Nat.add_le_add_right
#check Nat.add_le_add_left
#check Nat.add_lt_add_right
#check Nat.le_of_lt
#check Nat.lt_or_ge
#print axioms List.length_cons
