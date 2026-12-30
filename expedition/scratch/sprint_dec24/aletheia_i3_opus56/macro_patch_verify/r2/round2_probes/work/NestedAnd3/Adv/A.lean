namespace NestedAnd3
theorem t : (1 : Nat) = 1 ∧ (2 : Nat) = 2 ∧ ∀ n : Nat, n > 10 → n < 5 → n = n + 1 := by
  constructor
  · rfl
  · constructor
    · rfl
    · intro n h1 h2
      omega
end NestedAnd3
