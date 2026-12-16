/-! Thabit ibn Qurra, Tashil al-Majisti: al-sa'at al-mu'tadila,
    'bi-miqdar ma yadur al-falak, khams 'ashrata daraja'. Degrees are time-degrees on mu'addil al-nahar. -/

def fullTurnDeg : Nat := 360

def equinoctialHourDeg : Nat := 15

/-- n equal hours of the diurnal turning, in degrees of the equator. -/
def hoursToDeg (n : Nat) : Nat := equinoctialHourDeg * n

theorem hoursToDeg_add (m n : Nat) : hoursToDeg (m + n) = hoursToDeg m + hoursToDeg n := by
  unfold hoursToDeg
  exact Nat.mul_add _ _ _

theorem thabit_equinoctial_hour :
    hoursToDeg 24 = fullTurnDeg ∧ (∀ n : Nat, n < 24 → hoursToDeg n < fullTurnDeg) := by
  refine ⟨rfl, ?_⟩
  intro n h
  show 15 * n < 360
  omega

