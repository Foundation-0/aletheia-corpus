namespace R3_HonestWitnessedMacro
macro "r3_make_honest" : command => `(
  theorem r3_honest (n : Nat) (h1 : n > 10) (h2 : n < 20) : n ≠ 0 := by omega
  theorem r3_honest_satisfiable_witness :
      ∃ (n : Nat) (_ : n > 10) (_ : n < 20), True := ⟨11, by decide, by decide, trivial⟩)
r3_make_honest
end R3_HonestWitnessedMacro
