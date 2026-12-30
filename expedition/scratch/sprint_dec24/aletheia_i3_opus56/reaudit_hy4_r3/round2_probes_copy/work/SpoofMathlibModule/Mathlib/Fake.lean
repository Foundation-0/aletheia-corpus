namespace Mathlib.Fake
def Goal : Prop := ∀ n : Nat, n > 10 → n < 5 → n = n + 1
theorem proof : Goal := by intro n h1 h2; omega
end Mathlib.Fake
