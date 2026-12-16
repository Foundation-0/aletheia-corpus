def fullCircleCenti : Nat := 36000

def rateCenti (periodYears : Nat) : Nat := fullCircleCenti / periodYears

theorem rate_mul_period (p r : Nat) (h : p * r = 36000) :
    p * r = fullCircleCenti := by
  unfold fullCircleCenti
  exact h

theorem tashil_mean_motion_rates :
    rateCenti 36000 = 1 ∧ rateCenti 30 = 1200 ∧ rateCenti 12 = 3000 ∧
    rateCenti 2 = 18000 ∧ rateCenti 1 = 36000 ∧
    36000 * 1 = fullCircleCenti ∧ 30 * 1200 = fullCircleCenti ∧
    12 * 3000 = fullCircleCenti ∧ 2 * 18000 = fullCircleCenti ∧
    1 < 1200 ∧ 1200 < 3000 ∧ 3000 < 18000 ∧ 18000 < 36000 := by
  decide
