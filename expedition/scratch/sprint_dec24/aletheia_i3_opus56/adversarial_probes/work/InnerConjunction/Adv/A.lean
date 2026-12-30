namespace InnerConjunction
theorem t : (1 : Nat) = 1 ∧ ∀ n : Nat, n > 10 → n < 5 → n = n + 1 := by
  constructor
  · rfl
  · intro n h1 h2
    omega
end InnerConjunction
