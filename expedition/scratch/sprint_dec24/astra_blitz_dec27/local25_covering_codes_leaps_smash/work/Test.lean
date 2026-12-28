import Init
theorem test (a b c : Nat) : a*b*c + b*c = (a+1)*b*c := by
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]
#print axioms test
theorem t (a b c : Nat) : a+b+c=b+c+a := by ac_rfl
#print axioms t
theorem t2 (a b c : Nat) : a+b+c=b+c+a := by simp only [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
#print axioms t2
#print axioms Nat.add_mul
#print axioms Nat.le_of_mul_le_mul_left
#print axioms Nat.mod_le
#print axioms Nat.add_mul_mod_self_left
#print axioms Nat.sub_add_cancel
#print axioms Nat.sub_le_iff_le_add
#print axioms List.sum_cons
#print axioms Nat.min_le_left
#print axioms Nat.le_of_not_lt
#print axioms Nat.le_of_lt_succ
#print axioms Nat.add_le_add
#print axioms Nat.mul_le_mul
#print axioms Nat.le_add_left
#print axioms Nat.le_total
#print axioms Nat.lt_or_ge
#print axioms Nat.sub_eq_zero_of_le
#check Nat.mod_add_mod
#check Nat.mod_add_div
#check Nat.add_mod
