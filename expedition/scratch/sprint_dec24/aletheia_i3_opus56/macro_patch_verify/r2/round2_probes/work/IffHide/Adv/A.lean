namespace IffHide
theorem t (n : Nat) : (1 : Nat) = 1 ↔ ∀ n : Nat, n > 10 → n < 5 → n = n + 1 := by
  constructor
  · intro _; intro n h1 h2; omega
  · intro _; rfl
end IffHide
