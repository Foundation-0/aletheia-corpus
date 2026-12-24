def toSec (d h m s : Nat) : Nat := d * 86400 + h * 3600 + m * 60 + s

theorem toSec_lt_of_min_lt (d h m₁ s₁ m₂ s₂ : Nat) (hs : s₁ < 60) (hm : m₁ < m₂) :
    toSec d h m₁ s₁ < toSec d h m₂ s₂ := by
  unfold toSec
  omega

theorem battani_year_lt_ptolemy_year :
    toSec 365 5 46 24 < toSec 365 5 55 12 ∧
    toSec 365 5 55 12 - toSec 365 5 46 24 = 528 :=
  ⟨toSec_lt_of_min_lt 365 5 46 24 55 12 (by decide) (by decide), by decide⟩

