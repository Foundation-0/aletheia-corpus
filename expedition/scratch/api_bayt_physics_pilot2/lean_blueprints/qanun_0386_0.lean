/-- Season lengths in half-days; year in quarter-days (so half-year in eighths of a day is the same integer). -/
def springHalfDays : Nat := 2 * 94 + 1
def summerHalfDays : Nat := 2 * 92 + 1
def yearQuarterDays : Nat := 4 * 365 + 1

theorem qanun_vi7_seasons :
    summerHalfDays = 185 ∧ springHalfDays > summerHalfDays ∧
    4 * (springHalfDays + summerHalfDays) = yearQuarterDays + 35 := by
  decide

