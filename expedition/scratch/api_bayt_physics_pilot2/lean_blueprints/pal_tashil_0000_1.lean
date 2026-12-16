/-! Thabit ibn Qurra, Tashil al-Majisti: al-sa'at al-zamaniyya.
    azman sa'at al-nahar = nisf suds qaws al-nahar; azman sa'at al-layl = nisf suds qaws al-layl;
    qaws al-layl = ma yabqa li-tamam al-da'ira. Rationals a/12 = 15 encoded as a * 1 = 15 * 12. -/

def nightArc (D : Nat) : Nat := 360 - D

theorem equinox_instance : 180 * 1 = 15 * 12 ∧ nightArc 180 * 1 = 15 * 12 := ⟨rfl, rfl⟩

theorem thabit_temporal_hours (D : Nat) (h : D ≤ 360) :
    D + nightArc D = 12 * 30 ∧ (D * 1 = 15 * 12 ↔ nightArc D * 1 = 15 * 12) := by
  unfold nightArc
  constructor
  · omega
  · constructor
    · intro hx
      omega
    · intro hx
      omega

