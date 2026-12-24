/- Reading edition
Bounds evaluation row entries by powers of the largest absolute coordinate and applies a
matrix degree estimate to bound evaluation volume.
-/

import P.NumberFields.E.EvaluationAndDegreeBoundImportsPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace Auxiliary43

theorem generated_sections (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (e : ℕ) : A.B.toEquivariantModel.Generated (E.sectionSubmodule e) :=
  (E.word_saturatedFamily_and_sections (fun v => (E.fin v).2) e e).2

theorem one_le_max_abs_of_coprime {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem eval_row_natAbs_le_pow (p : ℤ × ℤ) (j : ℕ) (u : Unit) (i : Fin (j + 1)) :
    (evalRow p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [evalRow, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _) (Nat.pow_le_pow_left (le_max_right _ _) _)

theorem map_eval_row_eq_fiber_step (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) {p : ℤ × ℤ} (hp : E.IsAdapted ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.sectionSubmodule (j + 1)).map (intMatrixCast A.F (evalRow p (j + 1))) =
      (E.eval2 ((p.1 : A.F), (p.2 : A.F))).step ((E.degree2 : ℝ) - j) := by
  have hidx : E.stepIndex ((E.degree2 : ℝ) - j) = j + 1 := by
    show ((E.degree2 : ℤ) - ⌈(E.degree2 : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.degree2 : ℝ) - j⌉ = (E.degree2 : ℤ) - j := by
      rw [show (E.degree2 : ℝ) - j = (((E.degree2 : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.eval_step_eq_map hp, hidx]
  exact congrArg (fun t => (E.sectionSubmodule (j + 1)).map t) (map_evalRow (Int.castRingHom A.F) p (j + 1))

end Auxiliary43

open Auxiliary43 in
theorem fiber_step_degree_bound_holds : ∀ (_ : ArithmeticCore.NumberFields.BoxEstimates.Lengths.MatrixMapDegreeBound), EvalVolumeUpperBound := by
  intro baseRing A k E p j hcop hp hj
  have pos := one_le_max_abs_of_coprime hcop
  have K := baseRing A (evalRow p (j + 1)) (E.sectionSubmodule (j + 1)) (max p.1.natAbs p.2.natAbs ^ j)
    (generated_sections A E (j + 1)) (pow_ne_zero j (by omega)) (eval_row_natAbs_le_pow p j)
  rw [map_eval_row_eq_fiber_step A E hp j, Fintype.card_fin, Fintype.card_unit, Nat.cast_pow, Real.log_pow] at K
  have hm : sizeLogCost (j + 1 + 1) ≤ sizeLogCost (4 * E.degree2 + 1) := sizeLogCost_mono (by omega)
  have h₀ := sizeLogCost_nonneg (4 * E.degree2 + 1)
  have hK : mapDegreeDefect A (E.sectionSubmodule (j + 1)) (evalRow p (j + 1)) ≤
      FiniteRankModel.size2 ((E.eval2 ((p.1 : A.F), (p.2 : A.F))).step ((E.degree2 : ℝ) - j)) * (j * ht p) + 2 * sizeLogCost (j + 1 + 1) := by
    unfold mapDegreeDefect
    rw [ht, map_eval_row_eq_fiber_step A E hp j]
    exact K
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
