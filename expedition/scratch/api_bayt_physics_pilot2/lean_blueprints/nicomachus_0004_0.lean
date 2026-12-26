namespace BaytAlHikma.Nicomachus

structure Nisba where
  num : Nat
  den : Nat

def Nisba.mul (a b : Nisba) : Nisba := ⟨a.num * b.num, a.den * b.den⟩

def Nisba.equiv (a b : Nisba) : Prop := a.num * b.den = b.num * a.den

def octave : Nisba := ⟨2, 1⟩
def fifth : Nisba := ⟨3, 2⟩
def fourth : Nisba := ⟨4, 3⟩
def triple : Nisba := ⟨3, 1⟩
def quadruple : Nisba := ⟨4, 1⟩

theorem consonance_compounds :
    Nisba.equiv (Nisba.mul octave fifth) triple ∧
    Nisba.equiv (Nisba.mul octave octave) quadruple ∧
    Nisba.equiv (Nisba.mul fifth fourth) octave :=
  ⟨rfl, rfl, rfl⟩

end BaytAlHikma.Nicomachus

