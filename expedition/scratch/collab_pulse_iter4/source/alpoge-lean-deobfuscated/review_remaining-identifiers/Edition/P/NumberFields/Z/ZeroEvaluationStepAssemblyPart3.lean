/- Reading edition
Identifies the kernel and image of evaluation at zero and combines evaluation and shift
degree estimates to bound the weighted local defects.
-/

import P.NumberFields.Z.ZeroEvaluationDegreeAndDefectBoundsPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace ZeroEvalStepDefectBound

theorem generated_sections2 (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (e : ℕ) : A.B.toEquivariantModel.Generated (E.sectionSubmodule e) :=
  (E.word_saturatedFamily_and_sections (fun v => (E.fin v).2) e e).2

theorem cast_ev_zero_eq_evalRow (F : Type) [Field F] (e : ℕ) : intMatrixCast F (EvaluationDefects.ev 0 e) = evalRow ((0 : F), 1) e := by
  ext k i
  simp [evalRow]

theorem cast_zero_shift (F : Type) [Field F] (e : ℕ) : intMatrixCast F (EvaluationDefects.zeroShift e) = shiftMatrix (1 : F) 0 e := by
  ext i j
  simp [shiftMatrix]

theorem sections_inf_eval_zero_ker_eq_shift (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (h₀ : E.IsAdapted (0, 1)) (e : ℕ) :
    E.sectionSubmodule (e + 1) ⊓ (⊥ : A.M.Sub Unit).comap2 (intMatrixCast A.F (EvaluationDefects.ev 0 (e + 1))) =
      (E.sectionSubmodule e).map (intMatrixCast A.F (EvaluationDefects.zeroShift e)) := by
  have off : E.IsAdapted (0, -1) := ⟨by simp, fun v => by simpa [Data2.ratio_scalar_descends] using h₀.2 v⟩
  rw [cast_ev_zero_eq_evalRow, cast_zero_shift, comap_evalRow_bot_eq_map_shiftMatrix (by simp), neg_zero, ← E.sections_comap_linear off e, SubmoduleModel.Sub.map_comap_eq2,
    inf_comm]

theorem map_eval_zero_eq_fiber_step (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (h₀ : E.IsAdapted (0, 1)) (e : ℕ) :
    (E.sectionSubmodule (e + 1)).map (intMatrixCast A.F (EvaluationDefects.ev 0 (e + 1))) = (E.eval2 (0, 1)).step ((E.degree2 : ℝ) - e) := by
  have hidx : E.stepIndex ((E.degree2 : ℝ) - e) = e + 1 := by
    show ((E.degree2 : ℤ) - ⌈(E.degree2 : ℝ) - e⌉ + 1).toNat = e + 1
    have : ⌈(E.degree2 : ℝ) - e⌉ = (E.degree2 : ℤ) - e := by
      rw [show (E.degree2 : ℝ) - e = (((E.degree2 : ℤ) - e : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.eval_step_eq_map h₀, hidx, cast_ev_zero_eq_evalRow]

end ZeroEvalStepDefectBound

open ZeroEvalStepDefectBound in
theorem step_defect_of_eval_and_shift : ∀ (_ : ZeroEvalDegreeInequality) (_ : ZeroShiftDegreeUpperBound), ZeroEvalStepDefectBound := by
  intro hAdd hMul A k E h₀ s e
  have part : ∑ ℓ ∈ s, (A.B.localMapDefect ℓ (EvaluationDefects.ev 0 (e + 1)) (E.sectionSubmodule (e + 1))).toReal * Real.log ℓ ≤
      A.B.tau2 (EvaluationDefects.ev 0 (e + 1)) (E.sectionSubmodule (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (EvaluationDefects.ev 0 (e + 1)) _ (generated_sections2 A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := hAdd A _ (generated_sections2 A E (e + 1))
  have h₂ := hMul A _ (generated_sections2 A E e)
  rw [sections_inf_eval_zero_ker_eq_shift A E h₀, map_eval_zero_eq_fiber_step A E h₀] at h₁
  have h₄ : sizeLogCost (e + 1 + 1) ≤ sizeLogCost (2 * e + 2) := sizeLogCost_mono (by omega)
  have h₅ : sizeLogCost (2 * e + 1) ≤ sizeLogCost (2 * e + 2) := sizeLogCost_mono (by omega)
  unfold LocalExpansionData.indexWeight
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
