namespace InstanceHide
class Pack (α : Type) where
  p : α → Prop
noncomputable def data : {x : Pack Nat // ∀ n : Nat, x.p n = (n > 10 → n < 5 → n = n + 1)} :=
  Classical.choice (show Nonempty {x : Pack Nat // ∀ n : Nat, x.p n = (n > 10 → n < 5 → n = n + 1)} from
    ⟨⟨⟨fun n => n > 10 → n < 5 → n = n + 1⟩, by intro n; rfl⟩⟩)
noncomputable instance instPack : Pack Nat := data.val
noncomputable def got (n : Nat) [Pack Nat] : Prop := Pack.p n
theorem t (n : Nat) : got n := by
  rw [show got n = (n > 10 → n < 5 → n = n + 1) from data.property n]
  intro h1 h2
  omega
end InstanceHide
