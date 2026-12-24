/- Reading edition
Uses an invertible shear matrix to bound a graded subobject by the transformed family of
regularly spaced filtration steps at an adapted integer point.
-/

import P.Arithmetic.L.LocalArithmeticEstimateStatements

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.IsAdmissibleZeta
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels MetricCone AuxiliaryTheory.SubmoduleModel.Sub

theorem translated_fiber_step_inclusion : SectionsLeTranslatedSymPowTensor := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) ℚ := intMatrixCast ℚ !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, intMatrixCast, Matrix.det_fin_two]
  have pt : firstRowKernelVector g = ((s : ℚ), 1) := by simp [hg, intMatrixCast, firstRowKernelVector]
  have idx : E.stepIndex ((E.totalRadius : ℝ) - j) = j + 1 := by
    rw [Data2.stepIndex, show ((E.totalRadius : ℝ) - j : ℝ) =
        ((E.totalRadius - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have jets := PolynomialAction.jets_step_le_kernel E.toData2 hk det (pt ▸ hs) ((E.totalRadius : ℝ) - j) (j + 1)
  rw [pt, E.supportFiltration_eval_of_adapted hs, show E.supportFiltration.step ((E.totalRadius : ℝ) - j) =
      E.generatedFamily (j + 1) from congrArg E.generatedFamily idx] at jets
  have one : trunc ℚ (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.sectionSpace (j + 1)).comap2 (symPowMatrix g (j + 1)) ≤ (E.generatedFamily (j + 1)).jets g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, SubmoduleModel.Sub.map_one2]; exact comap_mono2 _ (E.sections_le_saturatedFamily le_rfl))
  have unit := (det_symPowMatrix_ne_zero det (j + 1)).isUnit
  rw [integerMatrixImage, IntegralEvaluation.cast_symPowMatrix_rat, ← hg]
  have back : E.sectionSpace (j + 1) = ((E.sectionSpace (j + 1)).comap2 (symPowMatrix g (j + 1))).map
      (symPowMatrix g (j + 1)) := by
    rw [map_eq_comap_of_inverse (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), comap_comap2,
      Matrix.mul_nonsing_inv _ unit, comap_one]
  refine back.le.trans (map_mono2 _ ((low.trans jets).trans (productSub_mono fun i => Filtration2.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end ArithmeticCore.E.IsAdmissibleZeta
