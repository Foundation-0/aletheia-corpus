theorem a : 1 = 1 := rfl where
  t (n : Nat) (h : n > 10) : n ≠ 0 := by omega
theorem a.t_satisfiable_witness : ∃ (n : Nat) (h : n > 10), True := ⟨11, by decide, trivial⟩
set_option pp.all true
#print a.t
#print a.t_satisfiable_witness
