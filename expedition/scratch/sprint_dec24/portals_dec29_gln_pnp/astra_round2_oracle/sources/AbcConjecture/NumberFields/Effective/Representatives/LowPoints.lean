import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites

open scoped NNReal

namespace AbcNumberFields.E.Rep.RepresentativeProofs.Low
open AbcFoundations AbcNumberFields.E AbcNumberFields.E.Rep

theorem lowMv : LowMv := by
  intro A d y R g hF hI
  exact ⟨hF.mv g, AbcFoundations.Heights.TameOperations.intLab_mv hI g, d.D_mv g hF⟩

theorem lowSmul : LowSmul := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.D_smul (k : ℝ≥0) 0 y
  rw [AbcFoundations.Fil.addConst_zero] at h
  rw [h, NNReal.coe_natCast]

theorem lowMv_of : LowMv_of := fun _ _ => lowMv

theorem lowSmul_of : LowSmul_of := fun _ _ => lowSmul

end AbcNumberFields.E.Rep.RepresentativeProofs.Low
