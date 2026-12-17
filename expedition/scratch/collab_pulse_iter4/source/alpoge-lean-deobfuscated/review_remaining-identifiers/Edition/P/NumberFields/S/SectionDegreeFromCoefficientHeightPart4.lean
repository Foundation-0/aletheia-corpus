/- Reading edition
Bounds the coefficient matrix height by (2H)^(e−1) and combines the preimage degree bound
with the jet filtration degree formula to bound section degrees below.
-/

import P.NumberFields.M.MatrixAndSectionDegreeEstimatesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths
open AuxiliaryTheory NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

variable {A : LocalExpansionData} {k : ℕ} (E : A.B.IntegralSupportData k)

private theorem generated_sigmaTensor_lam : A.B.toEquivariantModel.Generated (SupportReduction.lam E.z E.R) := by
  rw [SupportReduction.lam, productSub, ← Finset.inf_univ_eq_iInf]
  exact SubmoduleModel.Generated.finset_inf _ fun i _ => ((E.fin i.1).2 _).comap _

private theorem abs_mappedLift_le_H (v : Fin k) (i j : Fin 2) : |E.mappedLift v i j| ≤ E.H := by
  have le : (E.mappedLift v i j).natAbs ≤ matrixHeight (E.mappedLift v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.mappedLift v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)

private theorem one_le_H_of_one_le_totalRadius (hR : 1 ≤ E.degree2) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.mappedLift v = 0 := by
    ext i j
    simpa [h] using abs_mappedLift_le_H E v i j
  simpa [zero] using E.one v

private theorem co_matrix_height_le (e : ℕ) : matrixHeight (SupportReduction.co E.mappedLift E.R e) ≤ (2 * E.H) ^ (e - 1) := by
  refine Finset.sup_le fun ⟨⟨v, i⟩, j⟩ _ => ?_
  have adj : ∀ a b, |(E.mappedLift v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using abs_mappedLift_le_H E v _ _
  have int : |SupportReduction.co E.mappedLift E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [SupportReduction.co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using SupportReduction.abs_symPowMatrix_entry_le adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  zify
  simpa using int

theorem section_degree_bound_of_comap_lam (comap : ComapDegreeLowerBound) (lam : LamDegreeFormula) : SectionDegreeWithDefectsLowerBound := by
  intro A k E e s hR he
  have hH := one_le_H_of_one_le_totalRadius E hR
  have hN : 1 ≤ (2 * E.H) ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
  have law := comap A (SupportReduction.co E.mappedLift E.R e) (SupportReduction.lam E.z E.R) ((2 * E.H) ^ (e - 1)) s
    (generated_sigmaTensor_lam E) hN (co_matrix_height_le E e)
  rw [lam A E, ← SupportReduction.sections_eq_iInf_branchSpace E.toData2 E.cast E.one e, Fintype.card_fin, SupportReduction.card_jetIndex,
    ← LocalModels.Data2.degree2] at law
  have hNonpos := A.dg.nonpos _ (SubmoduleModel.Generated.map (intMatrixCast A.F (SupportReduction.binomialRowFactor (SupportReduction.co E.mappedLift E.R e)))
    (SubmoduleModel.Generated.blockSum (SubmoduleModel.Generated.top _) (generated_sigmaTensor_lam E)))
  have hReduction := SupportReduction.tower_error_le (e := e) (R := E.degree2) (H := E.H) (m := E.degree2) (by omega) le_rfl hR hH
  rw [SupportReduction.comapLogCost, Real.log_pow] at hReduction
  push_cast at law hReduction
  rw [Real.log_pow] at law
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.Lengths
