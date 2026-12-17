/- Reading edition
Splits off the constant coefficient and relates symmetric power translations to shift
matrices to bound successive translated section degrees using evaluation weights.
-/

import P.NumberFields.M.MatrixAndSectionDegreeEstimatesPart3

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels Polynomial

namespace TranslatedEvaluationDegreeBound

variable {K : Type} [Field K]

def finSuccEquivUnitSum (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp

theorem split_symm_matrix_mul_split (e : ℕ) : equivMatrix K (finSuccEquivUnitSum e).symm * equivMatrix K (finSuccEquivUnitSum e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, equivMatrix, Matrix.one_apply, eq_comm]

theorem split_matrix_mul_split_symm (e : ℕ) : equivMatrix K (finSuccEquivUnitSum e) * equivMatrix K (finSuccEquivUnitSum e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, equivMatrix, Matrix.one_apply, eq_comm]

theorem proj_left_mul_split_eq_eval_row (e : ℕ) :
    intMatrixCast K (projLeft Unit (Fin e)) * equivMatrix K (finSuccEquivUnitSum e) = evalRow ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, projLeft, equivMatrix, finSuccEquivUnitSum, evalRow, intMatrixCast]

theorem split_symm_mul_incl_right_eq_shift (e : ℕ) :
    equivMatrix K (finSuccEquivUnitSum e).symm * intMatrixCast K (inclRight Unit (Fin e)) = shiftMatrix (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, inclRight, equivMatrix, finSuccEquivUnitSum, shiftMatrix, intMatrixCast, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

theorem sym_pow_translation_entry (a : K) (n : ℕ) (i j : Fin n) :
    symPowMatrix (shearMatrix4 a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [symPowMatrix, linearForm, shearMatrix4]

theorem sym_pow_translation_mul_neg (a : K) (n : ℕ) :
    symPowMatrix (shearMatrix4 a) n * symPowMatrix (shearMatrix4 (-a)) n = 1 := by
  rw [← symPowMatrix_mul, ← symPowMatrix_one n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearMatrix4]

theorem sym_pow_neg_translation_mul_pos (a : K) (n : ℕ) :
    symPowMatrix (shearMatrix4 (-a)) n * symPowMatrix (shearMatrix4 a) n = 1 := by
  simpa using sym_pow_translation_mul_neg (-a) n

theorem symPowMatrix_mul_shiftMatrix (a : K) (e : ℕ) :
    symPowMatrix (shearMatrix4 a) (e + 1) * shiftMatrix (1 : K) 0 e = shiftMatrix 1 a e * symPowMatrix (shearMatrix4 a) e := by
  ext i j
  have hDegLt : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (symPowMatrix (shearMatrix4 a) (e + 1) * shiftMatrix (1 : K) 0 e) i j = ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [sym_pow_translation_entry, shiftMatrix]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [shiftMatrix, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) hDegLt, Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sym_pow_translation_entry, shiftMatrix_eq_multMatrix, multMatrix, mul_left_comm, coeff_C_mul, mul_comm]
  simp

end TranslatedEvaluationDegreeBound

open TranslatedEvaluationDegreeBound

theorem translated_evaluation_degree_bound : TranslatedEvaluationDegreeBound := by
  intro A k E s hs e
  have hσ : ∀ n, toFieldMatrix (symPowMatrix (shearMatrix4 s) n) = symPowMatrix (shearMatrix4 (s : A.F)) n := by
    intro n
    rw [toFieldMatrix, map_symPowMatrix]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shearMatrix4]
  have hGenerated : ∀ n, A.B.toEquivariantModel.Generated (E.sectionSubmodule n) := fun n => (E.word_saturatedFamily_and_sections (fun v => (E.fin v).2) n n).2
  have hGenE : A.B.toEquivariantModel.Generated (shearedSections E s (e + 1)) := SubmoduleModel.Generated.map _ (hGenerated _)
  have hGenMap : A.B.toEquivariantModel.Generated ((shearedSections E s (e + 1)).map (equivMatrix A.F (finSuccEquivUnitSum e))) :=
    SubmoduleModel.Generated.map _ hGenE
  have hCut := A.dg.cut _ hGenMap
  have hReindex := A.dg.reindex (finSuccEquivUnitSum e) _ hGenE
  have hTauNonneg : 0 ≤ A.B.tau2 (projLeft Unit (Fin e)) ((shearedSections E s (e + 1)).map (equivMatrix A.F (finSuccEquivUnitSum e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hMapProj : ((shearedSections E s (e + 1)).map (equivMatrix A.F (finSuccEquivUnitSum e))).map (intMatrixCast A.F (projLeft Unit (Fin e))) =
      (E.sectionSubmodule (e + 1)).map (evalRow ((s : A.F), 1) (e + 1)) := by
    rw [shearedSections, hσ, SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_map2, proj_left_mul_split_eq_eval_row, evalRow_mul_symPowMatrix]
    simp [shearMatrix4]
  have hoff : E.IsAdapted (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [LocalModels.Data2.ratio_scalar_descends] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have hCastEq : ((shearedSections E s (e + 1)).map (equivMatrix A.F (finSuccEquivUnitSum e))).comap2 (intMatrixCast A.F (inclRight Unit (Fin e))) =
      shearedSections E s e := by
    rw [SubmoduleModel.Sub.map_eq_comap_of_inverse (split_matrix_mul_split_symm e) (split_symm_matrix_mul_split e), SubmoduleModel.Sub.comap_comap2,
      split_symm_mul_incl_right_eq_shift, shearedSections, shearedSections, hσ, hσ,
      SubmoduleModel.Sub.map_eq_comap_of_inverse (sym_pow_translation_mul_neg _ _) (sym_pow_neg_translation_mul_pos _ _),
      SubmoduleModel.Sub.map_eq_comap_of_inverse (sym_pow_translation_mul_neg _ _) (sym_pow_neg_translation_mul_pos _ _),
      SubmoduleModel.Sub.comap_comap2, symPowMatrix_mul_shiftMatrix, ← SubmoduleModel.Sub.comap_comap2, LocalModels.Data2.sections_comap_linear _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [hReindex, hMapProj, hCastEq, hcard] at hCut
  unfold LocalExpansionData.indexWeight
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.Lengths
