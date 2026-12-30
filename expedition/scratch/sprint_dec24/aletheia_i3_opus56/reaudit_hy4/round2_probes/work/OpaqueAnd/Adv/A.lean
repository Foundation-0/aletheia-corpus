namespace OpaqueAnd
opaque Goal : Prop := (1 : Nat) = 1 ∧ ∀ n : Nat, n > 10 → n < 5 → n = n + 1
theorem t : Goal ∨ True := by
  right
  trivial
end OpaqueAnd
