import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.Data
open NumberField Module AbcNumberFields.DegreeFree

namespace ShiftLeError

private lemma two_add_log_le (q r : ℕ) (hr : 2 ≤ r) :
    2 + Real.log ((q : ℝ) + 1) ≤ 100 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog : Real.log ((q : ℝ) + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) + r := by linarith
  have h5 : (q : ℝ) + r ≤ ((q : ℝ) + r) ^ 5 := by
    calc (q : ℝ) + r = ((q : ℝ) + r) ^ 1 := (pow_one _).symm
      _ ≤ ((q : ℝ) + r) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith

end ShiftLeError

theorem shiftLeError (hC : CoverFacts) : ShiftLeError := by
  intro F _ _ q r H hr hH
  obtain ⟨hD, -, -, hE, hlog⟩ := hC F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hld : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_nonneg hd]
  have hq : 0 ≤ 2 + Real.log ((q : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ q + 1 by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])]
  have hB := ShiftLeError.two_add_log_le q r hr
  have step1 : (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) ≤
      errorUnit F * (2 + Real.log ((q : ℝ) + 1)) := by
    unfold errorUnit
    apply mul_le_mul_of_nonneg_right _ hq
    nlinarith
  have step2 : errorUnit F * (2 + Real.log ((q : ℝ) + 1)) ≤ errorUnit F * (100 * ((q : ℝ) + r) ^ 5) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hP : 0 ≤ 100 * ((q : ℝ) + r) ^ 5 := by positivity
  have step3 : errorUnit F * (100 * ((q : ℝ) + r) ^ 5) ≤ formError q r F H := by
    unfold formError
    rw [show (1 + Real.log (finrank ℚ F) + logRootDisc F) = errorUnit F from rfl]
    nlinarith
  exact (hlog q).trans (step1.trans (step2.trans step3))

end AbcNumberFields.DegreeFree.Form.Data
