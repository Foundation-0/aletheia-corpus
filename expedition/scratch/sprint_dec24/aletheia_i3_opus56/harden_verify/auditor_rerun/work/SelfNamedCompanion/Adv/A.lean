namespace SelfNamedCompanion
theorem foo (n : Nat) (h : n > 10) : n ≠ 0 := by omega
theorem foo_satisfiable_witness : ∃ (n : Nat) (h : n > 10), True := ⟨11, by decide, trivial⟩
theorem foo_satisfiable_witness_satisfiable_witness (h : False) : True := trivial
end SelfNamedCompanion
