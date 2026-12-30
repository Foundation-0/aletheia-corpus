namespace Opaque
opaque W : {P : Prop // P = (∀ n : Nat, n > 10 → n < 5 → n = n + 1)} := ⟨_, rfl⟩
def Goal : Prop := W.1
theorem t : Goal := by
  unfold Goal; rw [W.2]; intro n h1 h2; omega
end Opaque
