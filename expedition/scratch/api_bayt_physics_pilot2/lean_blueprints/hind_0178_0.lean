def minutesInCircuit : Nat := 360 * 60

def orbitMeasure (jawzanPerMinute : Nat) : Nat := jawzanPerMinute * minutesInCircuit

theorem orbitMeasure_eq (m : Nat) : orbitMeasure m = m * 21600 := rfl

theorem balabhadra_moon_orbit : orbitMeasure 15 = 324000 ∧ (∀ m : Nat, orbitMeasure m = m * 21600) :=
  ⟨by decide, orbitMeasure_eq⟩

