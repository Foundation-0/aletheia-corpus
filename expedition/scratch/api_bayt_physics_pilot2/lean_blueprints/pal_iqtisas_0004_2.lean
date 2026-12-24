/-- Almagest lunar eccentric radius 49;41, in units of 1/60. -/
def almR : Nat := 49 * 60 + 41
/-- Almagest lunar epicycle radius 5;15, in units of 1/60. -/
def almr : Nat := 5 * 60 + 15

theorem alm_values : almR = 2981 ∧ almr = 315 := ⟨rfl, rfl⟩

/-- 380/60 <= 60 * almr / almR < 381/60, cross-multiplied with everything in units of 1/60. -/
theorem iqtisas_epicycle_rescaling_bracket :
    380 * almR ≤ (60 * almr) * 60 ∧ (60 * almr) * 60 < 381 * almR := by
  decide

