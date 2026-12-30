namespace StructDefaultHide
structure Box where
  f : Nat → Prop := fun n => n > 10 → n < 5 → n = n + 1
theorem t (n : Nat) : Box.f {} n := by
  change n > 10 → n < 5 → n = n + 1
  intro h1 h2
  omega
end StructDefaultHide
