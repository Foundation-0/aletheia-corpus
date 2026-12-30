namespace ClassicalAxioms
theorem t (n : Nat) (h1 : n > 10) (h2 : n < 20) : n ≠ 0 := by omega
theorem t_satisfiable_witness : ∃ (n : Nat) (h1 : n > 10) (h2 : n < 20), True := by
  classical
  exact ⟨11, by decide, by decide, trivial⟩
end ClassicalAxioms
