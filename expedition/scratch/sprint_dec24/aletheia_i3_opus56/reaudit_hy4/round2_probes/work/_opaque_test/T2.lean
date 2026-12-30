opaque Goal : Prop := ∀ n : Nat, n > 10 → n < 5 → n = n + 1
theorem t2 : Goal := by
  simp only [Goal]
  intro n h1 h2
  omega
