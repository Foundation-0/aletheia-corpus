namespace HonestAndWitnessed
theorem t : (∀ n : Nat, n > 10 → n < 20 → True) ∧ (∀ m : Nat, m > 0 → m < 5 → True) := by
  constructor
  · intro n h1 h2; trivial
  · intro m h1 h2; trivial
theorem t_satisfiable_witness_1 : ∃ (n : Nat) (_ : n > 10) (_ : n < 20), True := ⟨11, by decide, by decide, trivial⟩
theorem t_satisfiable_witness_2 : ∃ (m : Nat) (_ : m > 0) (_ : m < 5), True := ⟨1, by decide, by decide, trivial⟩
end HonestAndWitnessed
