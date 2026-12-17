/- Reading edition
Uses an invertible shear at an adapted point to contain sections in the symmetric power
image of a tensor of spaced fiber steps.
-/

import P.NumberFields.S.ShearedSectionsAndShiftedFiberDefectsPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open AuxiliaryTheory AuxiliaryTheory.LocalModels MetricCone AuxiliaryTheory.SubmoduleModel.Sub ArithmeticCore.NumberFields

theorem sections_le_sheared_fiber_steps : SectionsLeShearedFiberSteps := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) A.F := !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, Matrix.det_fin_two]
  have pt : firstRowKernelVector g = (s, 1) := by simp [hg, firstRowKernelVector]
  have idx : E.stepIndex ((E.totalRadius : ℝ) - j) = j + 1 := by
    rw [Data2.stepIndex, show ((E.totalRadius : ℝ) - j : ℝ) = ((E.totalRadius - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have jets := PolynomialAction.jets_step_le_kernel E.toData2 hk det (pt ▸ hs) ((E.totalRadius : ℝ) - j) (j + 1)
  rw [pt, E.supportFiltration_eval_of_adapted hs, show E.supportFiltration.step ((E.totalRadius : ℝ) - j) = E.generatedFamily (j + 1) from congrArg E.generatedFamily idx] at jets
  have one : trunc A.F (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.sectionSpace (j + 1)).comap2 (symPowMatrix g (j + 1)) ≤ (E.generatedFamily (j + 1)).jets g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, SubmoduleModel.Sub.map_one2]; exact comap_mono2 _ (E.sections_le_saturatedFamily le_rfl))
  have unit := (det_symPowMatrix_ne_zero det (j + 1)).isUnit
  have back : E.sectionSpace (j + 1) = ((E.sectionSpace (j + 1)).comap2 (symPowMatrix g (j + 1))).map (symPowMatrix g (j + 1)) := by
    rw [map_eq_comap_of_inverse (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), comap_comap2,
      Matrix.mul_nonsing_inv _ unit, comap_one]
  refine back.le.trans (map_mono2 _ ((low.trans jets).trans (productSub_mono fun i => Filtration2.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
