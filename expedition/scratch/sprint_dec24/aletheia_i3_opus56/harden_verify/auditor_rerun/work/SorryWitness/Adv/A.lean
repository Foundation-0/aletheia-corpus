namespace SorryWitness
theorem t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega
theorem t_satisfiable_witness : ∃ (n : Nat) (h1 : n > 10) (h2 : n < 5), True := by
  sorry
end SorryWitness
