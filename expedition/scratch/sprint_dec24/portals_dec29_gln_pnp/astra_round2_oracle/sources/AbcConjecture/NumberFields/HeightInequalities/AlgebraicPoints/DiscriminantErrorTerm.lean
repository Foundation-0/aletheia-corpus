import AbcConjecture.NumberFields.AllDegrees.Vojta.FromProductFormula

namespace AbcNumberFields.DegreeFree.Vojta
open NumberField Module

private theorem logRootDisc_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDisc F := by
  unfold logRootDisc
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem one_le_one_add_log_finrank (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith

theorem scaleLossLaws : ScaleLossLaws := by
  intro F _ _
  have hd := one_le_one_add_log_finrank F
  have hD : 1 ≤ 1 + logRootDisc F := by linarith [logRootDisc_nonneg F]
  refine ⟨by simp [scaleLoss, fieldError], fun B => ⟨?_, ?_, fun B' hB => ?_⟩⟩
  · unfold scaleLoss
    linarith [one_le_pow₀ (n := B) hd]
  · unfold threshold scaleLoss
    ring
  · unfold scaleLoss
    exact add_le_add (pow_le_pow_right₀ hd hB) le_rfl

end AbcNumberFields.DegreeFree.Vojta
