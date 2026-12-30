namespace OrHide
theorem t (n : Nat) : (1 : Nat) = 1 ∨ ∀ n : Nat, n > 10 → n < 5 → n = n + 1 := by
  left
  rfl
end OrHide
