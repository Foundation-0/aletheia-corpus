namespace CustomAxiomWitness
theorem t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega
axiom bad : ∃ (n : Nat) (h1 : n > 10) (h2 : n < 5), True
theorem t_satisfiable_witness : ∃ (n : Nat) (h1 : n > 10) (h2 : n < 5), True := bad
end CustomAxiomWitness
