#print axioms Nat.add_assoc
#print axioms Nat.mul_comm
#print axioms Nat.succ_le_succ
#print axioms Nat.zero_le
#print axioms Nat.mul_succ
#print axioms Nat.add_le_add
#print axioms Nat.not_succ_le_zero
example (a b c : Nat) : a*(b*c) = a*b*c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ b c, Nat.mul_add, ih, Nat.mul_succ]
