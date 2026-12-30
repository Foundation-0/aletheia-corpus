namespace ClassMethodHide
class Bad (α : Type) where
  f : α → Prop
instance instBadNat : Bad Nat where
  f := fun n => n > 10 → n < 5 → n = n + 1
theorem t (n : Nat) : @Bad.f Nat instBadNat n := by
  change n > 10 → n < 5 → n = n + 1
  intro h1 h2
  omega
end ClassMethodHide
