opaque Goal : Prop := ∀ n : Nat, n > 10 → n < 5 → n = n + 1
theorem t1 : Goal := by
  rw [Goal]
  intro n h1 h2
  omega
