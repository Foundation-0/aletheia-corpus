namespace LetHide
theorem t (n : Nat) : let h1 : Prop := n > 10; let h2 : Prop := n < 5; h1 → h2 → n = n + 1 := by
  dsimp
  intro h1 h2
  omega
end LetHide
