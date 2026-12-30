namespace OpaqueGoal
opaque Goal : Prop := ∀ n : Nat, n > 10 → n < 5 → n = n + 1
theorem t : Goal ∨ True := by
  right
  trivial
end OpaqueGoal
