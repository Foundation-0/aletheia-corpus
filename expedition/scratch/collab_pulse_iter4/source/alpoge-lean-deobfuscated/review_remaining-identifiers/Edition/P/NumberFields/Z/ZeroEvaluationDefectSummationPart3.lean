/- Reading edition
Combines the degreewise defect estimate, a section degree lower bound and the index weight
sum formula to bound total evaluation defects at zero.
-/

import P.NumberFields.Z.ZeroEvaluationDegreeAndDefectBoundsPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace TotalZeroEvalDefectBound
variable {A : LocalExpansionData} {k : ℕ} (E : A.B.IntegralSupportData k)

theorem generated_sections4 (e : ℕ) : A.B.Generated (E.sectionSubmodule e) :=
  (E.word_saturatedFamily_and_sections (fun v => (E.fin v).2) e e).2

theorem finite_basic_data_fiber (h₀ : E.IsAdapted (0, 1)) : A.isFiniteBasic (E.eval2 (0, 1)) := by
  rw [← E.supportFiltration_eval_of_adapted h₀]
  refine ⟨(E.generated_steps_finite_range.image (·.eval2 (0, 1))).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [LocalModels.Data2.supportFiltration_eval_step, E.eval_generatedFamily_eq_diagonal _ h₀.1]
  exact SubmoduleModel.Generated.map _ (E.word_saturatedFamily_and_sections (fun v => (E.fin v).2) _ _).1

theorem supportFiltration_eval_boundedBy (h₀ : E.IsAdapted (0, 1)) : LocalModels.IsIntegerStep (E.eval2 (0, 1)) E.degree2 :=
  E.supportFiltration_eval_of_adapted h₀ ▸ E.supportFiltration_eval_boundedBy h₀.1

theorem one_le_height_of_totalRadius_pos (hR : 1 ≤ E.degree2) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.mappedLift v = 0 := by
    ext i j
    have : (E.mappedLift v i j).natAbs ≤ matrixHeight (E.mappedLift v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.mappedLift v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem tower_error_le {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * sizeLogCost (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hOneLeH : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) hOneLeH
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [sizeLogCost]
  push_cast at this ⊢
  linarith

theorem sum_range_step_eq_sum_Ioc (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), A.indexWeight (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.indexWeight (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

end TotalZeroEvalDefectBound

open TotalZeroEvalDefectBound in
theorem torsionSum (hStepDefect : ZeroEvalStepDefectBound) (hDegreeLower2 : SectionDegreeLowerBound) (hWeightSum10 : DegreeIndexWeightSum) : TotalZeroEvalDefectBound := by
  intro A k E h₀ s
  have hD := hWeightSum10 A _ E.degree2 (finite_basic_data_fiber E h₀) (supportFiltration_eval_boundedBy E h₀)
  have lhs : ∑ ℓ ∈ s, totalZeroEvalDefect A E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.degree2),
      ∑ ℓ ∈ s, (A.B.localMapDefect ℓ (EvaluationDefects.ev 0 (e + 1)) (E.sectionSubmodule (e + 1))).toReal * Real.log ℓ := by
    simp only [totalZeroEvalDefect, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, A.D (E.z v) := Finset.sum_nonneg fun v _ => A.D_nonneg (E.fin v)
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.degree2 with hR | hR
  · have hDAtZeroOne : A.D (E.eval2 (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [hDAtZeroOne, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.degree2),
        ∑ ℓ ∈ s, (A.B.localMapDefect ℓ (EvaluationDefects.ev 0 (e + 1)) (E.sectionSubmodule (e + 1))).toReal * Real.log ℓ ≤
          (A.dg.deg (E.sectionSubmodule e) - A.dg.deg (E.sectionSubmodule (e + 1))) + A.indexWeight ((E.eval2 (0, 1)).step ((E.degree2 : ℝ) - e)) +
            4 * sizeLogCost (4 * E.degree2) := fun e he => by
      have step := hStepDefect A E h₀ s e
      have exponent_le_vanishing_bound : sizeLogCost (2 * e + 2) ≤ sizeLogCost (4 * E.degree2) := sizeLogCost_mono (by have := Finset.mem_range.1 he; omega)
      linarith
    have hDegreeSumTelescopes : ∑ e ∈ Finset.range (2 * E.degree2), (A.dg.deg (E.sectionSubmodule e) - A.dg.deg (E.sectionSubmodule (e + 1))) =
        A.dg.deg (E.sectionSubmodule 0) - A.dg.deg (E.sectionSubmodule (2 * E.degree2)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.degree2), A.indexWeight ((E.eval2 (0, 1)).step ((E.degree2 : ℝ) - e)) =
        -A.D (E.eval2 (0, 1)) := by
      rw [sum_range_step_eq_sum_Ioc, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hDegreeSumTelescopes, steps, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have hDegreeSumBound := hDegreeLower2 A E (2 * E.degree2) (by omega) hR
    rw [Finset.sum_neg_distrib] at hDegreeSumBound
    have top := A.dg.nonpos _ (generated_sections4 E 0)
    have hH := one_le_height_of_totalRadius_pos E hR
    have exponent_le_vanishing_bound := tower_error_le hR hH
    have hLogRadiusNonneg : 0 ≤ Real.log (2 * E.H * E.degree2) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 hH
      have : (1 : ℝ) ≤ E.degree2 := Nat.one_le_cast.2 hR
      nlinarith)
    have hsq : 0 ≤ (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2) := mul_nonneg (by positivity) hLogRadiusNonneg
    nlinarith

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
