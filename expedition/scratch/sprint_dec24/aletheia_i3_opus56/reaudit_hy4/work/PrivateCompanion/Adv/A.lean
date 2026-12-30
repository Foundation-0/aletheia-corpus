namespace PrivateCompanion
theorem t (n : Nat) (h : n > 10) : n ≠ 0 := by omega
private theorem t_satisfiable_witness : ∃ (n : Nat) (_ : n > 10), True := ⟨11, by decide, trivial⟩
end PrivateCompanion
