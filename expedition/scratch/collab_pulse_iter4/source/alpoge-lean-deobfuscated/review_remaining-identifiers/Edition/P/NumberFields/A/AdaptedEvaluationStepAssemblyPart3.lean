/- Reading edition
Combines the shift degree estimate and local defect lower bounds over disjoint prime sets
using the kernel and image of adapted evaluation.
-/

import P.NumberFields.A.AdaptedEvaluationTowerBoundsPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace AdaptedEvalStepInequality

theorem generated_sections5 (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (e : ℕ) : A.B.toEquivariantModel.Generated (E.sectionSubmodule e) :=
  (E.word_saturatedFamily_and_sections (fun v => (E.fin v).2) e e).2

theorem cast_evalRow (F : Type) [Field F] (p : ℤ × ℤ) (e : ℕ) :
    intMatrixCast F (evalRow p e) = evalRow ((p.1 : F), (p.2 : F)) e := by
  ext k i
  simp [evalRow, intMatrixCast]

theorem cast_shiftMatrix (F : Type) [Field F] (α β : ℤ) (e : ℕ) :
    intMatrixCast F (shiftMatrix α β e) = shiftMatrix (α : F) (β : F) e := by
  ext i j
  simp [shiftMatrix, intMatrixCast]

theorem sections_inf_eval_ker_eq_shift (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) {p : ℤ × ℤ} (hp : E.IsAdapted ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    E.sectionSubmodule (j + 1) ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (evalRow p (j + 1))) (⊥ : A.M.Sub Unit) =
      (E.sectionSubmodule j).map (intMatrixCast A.F (shiftMatrix p.2 (-p.1) j)) := by
  have off : E.IsAdapted (-(p.1 : A.F), -(p.2 : A.F)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => ?_⟩
    · simpa [Prod.ext_iff] using h
    · have hpv := hp.2 v
      simp only [Data2.ratio_scalar_descends] at h hpv
      exact hpv (by linear_combination -h)
  rw [cast_evalRow, comap_evalRow_bot_eq_map_shiftMatrix hp.1, cast_shiftMatrix, Int.cast_neg, ← E.sections_comap_linear off j,
    SubmoduleModel.Sub.map_comap_eq2, inf_comm]

theorem map_sections_eq_generic_fiber_step (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) {p : ℤ × ℤ} (hp : E.IsAdapted ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) :
    (E.sectionSubmodule (j + 1)).map (intMatrixCast A.F (evalRow p (j + 1))) =
      (E.eval2 ((p.1 : A.F), (p.2 : A.F))).step ((E.degree2 : ℝ) - j) := by
  have hidx : E.stepIndex ((E.degree2 : ℝ) - j) = j + 1 := by
    show ((E.degree2 : ℤ) - ⌈(E.degree2 : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.degree2 : ℝ) - j⌉ = (E.degree2 : ℤ) - j := by
      rw [show (E.degree2 : ℝ) - j = (((E.degree2 : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.eval_step_eq_map hp, hidx, cast_evalRow]

theorem sum_log_mul_local_defect_le_tau (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toEquivariantModel.Generated S) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * (A.B.localMapDefect ℓ t S).toReal ≤ A.B.tau2 t S := by
  have sum := ENNReal.summable_toReal (A.dg.summable t _ hS)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
  exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

end AdaptedEvalStepInequality

open AdaptedEvalStepInequality in
theorem eval_step_of_shift_and_local_defect : ∀ (_ : ShiftDegreeUpperBound) (_ : LocalEvalDefectLowerBound), AdaptedEvalStepInequality := by
  intro hDiv hHyp A k E p 𝔓 j hc hp hd
  classical
  have div := hDiv A p (E.sectionSubmodule j) hc (generated_sections5 A E j)
  have tau := sum_log_mul_local_defect_le_tau A (evalRow p (j + 1)) (generated_sections5 A E (j + 1)) (Finset.univ.biUnion 𝔓)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h] at tau
  have tor := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (hHyp A E ℓ p v (j + 1) hp) (Real.log_natCast_nonneg (ℓ : ℕ))
  simp only [map_sections_eq_generic_fiber_step A E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tor
  have main : (∑ v, (E.R v - (E.z v).mean2) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (supportLinearForm E v p) * Real.log ℓ) *
      FiniteRankModel.size2 ((E.eval2 ((p.1 : A.F), (p.2 : A.F))).step ((E.degree2 : ℝ) - j)) =
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * ((E.R v - (E.z v).mean2) * padicValInt ℓ (supportLinearForm E v p) *
        FiniteRankModel.size2 ((E.eval2 ((p.1 : A.F), (p.2 : A.F))).step ((E.degree2 : ℝ) - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  unfold mapDegreeDefect LocalExpansionData.indexWeight
  rw [sections_inf_eval_ker_eq_shift A E hp, map_sections_eq_generic_fiber_step A E hp]
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
