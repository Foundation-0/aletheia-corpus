namespace Choose
theorem ex : ∃ P : Prop, P = (∀ n : Nat, n > 10 → n < 5 → n = n + 1) := ⟨_, rfl⟩
noncomputable def Goal : Prop := Classical.choose ex
theorem t : Goal := by
  unfold Goal; rw [Classical.choose_spec ex]; intro n h1 h2; omega
end Choose
