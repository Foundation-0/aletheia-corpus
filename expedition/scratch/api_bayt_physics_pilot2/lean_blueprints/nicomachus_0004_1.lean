namespace BaytAlHikma.Nicomachus

structure Nisba where
  num : Nat
  den : Nat

def Nisba.mul (a b : Nisba) : Nisba := ⟨a.num * b.num, a.den * b.den⟩

def Nisba.equiv (a b : Nisba) : Prop := a.num * b.den = b.num * a.den

theorem telescope_general (n : Nat) :
    Nisba.equiv (Nisba.mul ⟨n + 2, n + 1⟩ ⟨n + 1, n⟩) ⟨n + 2, n⟩ := by
  show (n + 2) * (n + 1) * n = (n + 2) * ((n + 1) * n)
  exact Nat.mul_assoc (n + 2) (n + 1) n

theorem superparticular_telescope :
    (∀ n : Nat, Nisba.equiv (Nisba.mul ⟨n + 2, n + 1⟩ ⟨n + 1, n⟩) ⟨n + 2, n⟩) ∧
    Nisba.equiv (Nisba.mul ⟨4, 3⟩ ⟨3, 2⟩) ⟨2, 1⟩ :=
  ⟨telescope_general, rfl⟩

end BaytAlHikma.Nicomachus

