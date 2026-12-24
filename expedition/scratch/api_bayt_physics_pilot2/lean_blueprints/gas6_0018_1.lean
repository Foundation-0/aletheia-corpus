def toSec (d h m s : Nat) : Nat := d * 86400 + h * 3600 + m * 60 + s

def sexa2 (a b c : Nat) : Nat := a * 3600 + b * 60 + c

theorem year_lengths_sexagesimal :
    sexa2 365 14 26 * 24 = toSec 365 5 46 24 ∧
    sexa2 365 14 48 * 24 = toSec 365 5 55 12 ∧
    sexa2 365 14 48 * 300 = (365 * 300 + 75 - 1) * 3600 ∧
    sexa2 365 14 48 - sexa2 365 14 26 = 22 := by
  decide

