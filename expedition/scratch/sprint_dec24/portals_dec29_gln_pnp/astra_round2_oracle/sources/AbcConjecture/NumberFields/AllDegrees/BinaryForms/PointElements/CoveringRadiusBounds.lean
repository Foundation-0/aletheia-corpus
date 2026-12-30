import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.Data
open NumberField Module AbcNumberFields.DegreeFree

private lemma six_lt_exp_two : (6 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

private lemma log_six_lt_two : Real.log 6 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr six_lt_exp_two

private lemma log_four_lt_two : Real.log 4 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [six_lt_exp_two])

private lemma one_le_degree (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma logRootDisc_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDisc F := by
  unfold logRootDisc
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

private lemma coverLog_eq (F : Type) [Field F] [NumberField F] :
    coverLog F = Real.log 6 + 2 * Real.log (finrank ℚ F) + logRootDisc F := by
  have hd : (0 : ℝ) < finrank ℚ F := by linarith [one_le_degree F]
  unfold coverLog coverRadius
  have e : (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDisc F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDisc F) := by ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; ring

theorem coverFacts : CoverFacts := by
  intro F _ _
  have hd := one_le_degree F
  have hL := logRootDisc_nonneg F
  have hlogd : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hprod : 0 ≤ Real.log (finrank ℚ F) * logRootDisc F := mul_nonneg hlogd hL
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · unfold coverRadius
    have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : 1 ≤ Real.exp (logRootDisc F) := Real.one_le_exp hL
    nlinarith
  · rw [coverLog_eq]
    unfold errorUnit
    nlinarith [log_six_lt_two]
  · unfold errorUnit
    nlinarith
  · intro q
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hle : 2 * ((finrank ℚ F : ℝ) + q + 1) ≤ 4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1) := by nlinarith
    have hpos : (0 : ℝ) < 2 * ((finrank ℚ F : ℝ) + q + 1) := by linarith
    calc Real.log (2 * ((finrank ℚ F : ℝ) + q + 1))
        ≤ Real.log (4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1)) := Real.log_le_log hpos hle
      _ = Real.log 4 + Real.log (finrank ℚ F) + Real.log ((q : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) hq1.ne', Real.log_mul (by norm_num) (by linarith)]
      _ ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) := by
        nlinarith [log_four_lt_two, mul_nonneg hlogd hlq]

end AbcNumberFields.DegreeFree.Form.Data
