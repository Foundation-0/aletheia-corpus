namespace IrreducibleHide
@[irreducible] def Goal : Prop := ∀ n : Nat, n > 10 → n < 5 → n = n + 1
theorem t : Goal := by
  unfold Goal
  intro n h1 h2
  omega
end IrreducibleHide
