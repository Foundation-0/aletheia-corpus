/- Reading edition
Sums degree inequalities for successive evaluation maps and reindexes filtration steps to
bound logarithmically weighted local defects over any finite set of primes.
-/

import P.Arithmetic.E.EvaluationDefectAndLocalHeightBoundsPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.IsAdmissibleZeta
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone

variable {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ} (E : IntegralSupportData A k)

theorem sum_range_deg_step_eq_sum_Ioc (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), d.deg (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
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

theorem sum_local_defect_mul_log_le_deg_diff (h₀ : E.IsAdapted (0, 1)) (s : Finset Nat.Primes) (e : ℕ) :
    ∑ ℓ ∈ s, A.localDefect ℓ (EvaluationDefects.ev 0 (e + 1)) (E.sectionSubmodule (e + 1)) * Real.log ℓ ≤
      d.deg (E.sectionSubmodule e) - d.deg (E.sectionSubmodule (e + 1)) + d.deg ((E.eval2 (0, 1)).step ((E.degree2 : ℝ) - e)) +
        4 * sizeLogCost (2 * e + 2) := by
  have word := generated_sections_of_finite_basic E.toData2 E.fin
  have part : ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (EvaluationDefects.ev 0 (e + 1)) (E.sectionSubmodule (e + 1)) ≤
      A.tau2 (EvaluationDefects.ev 0 (e + 1)) (E.sectionSubmodule (e + 1)) :=
    (summable_log_mul_localDefect (d.summable (EvaluationDefects.ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hq : intPairToRat (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [intPairToRat]
  have im : mapIntMatrix (EvaluationDefects.ev 0 (e + 1)) (E.sectionSubmodule (e + 1)) = (E.eval2 (0, 1)).step ((E.degree2 : ℝ) - e) := by
    have h := IntegralEvaluation.eval_image_eq_step (p := (0, 1)) E (by rw [hq]; exact h₀) e
    rw [hq] at h
    exact h
  have h₁ := EvaluationDefects.volume_eval_zero_le d (word (e + 1))
  have h₂ := EvaluationDefects.degree_zero_shift_le d (word e)
  have h₄ : sizeLogCost (e + 1 + 1) ≤ sizeLogCost (2 * e + 2) := sizeLogCost_mono (by omega)
  have h₅ : sizeLogCost (2 * e + 1) ≤ sizeLogCost (2 * e + 2) := sizeLogCost_mono (by omega)
  rw [DegreeTheory.volume3, EvaluationDefects.ker_eval_zero_sections_eq_shift E h₀, im] at h₁
  simp only [mul_comm _ (Real.log _)]
  linarith

theorem weighted_total_local_defect_le : PointMorphisms := by
  intro A d k E h₀ s
  have word := generated_sections_of_finite_basic E.toData2 E.fin
  have hq : intPairToRat (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [intPairToRat]
  have hFiberBound : LocalModels.IsIntegerStep (E.eval2 (0, 1)) E.degree2 := by
    have h := IntegralEvaluation.supportFiltration_eval_boundedBy (p := (0, 1)) E (by rw [hq]; exact h₀)
    rw [hq] at h
    exact h
  have hD := d.adjustedD_eq_neg_sum (LocalPointData.triv A) (finite_basic_data_fiber E.toData2 E.fin (0, 1)) hFiberBound
  simp only [d.adjustedD_triv, d.adjustedDegree_triv] at hD
  have lhs : ∑ ℓ ∈ s, EvaluationDefects.totalLocalDefect E ℓ * Real.log ℓ =
      ∑ e ∈ Finset.range (2 * E.degree2), ∑ ℓ ∈ s, A.localDefect ℓ (EvaluationDefects.ev 0 (e + 1)) (E.sectionSubmodule (e + 1)) * Real.log ℓ := by
    simp only [EvaluationDefects.totalLocalDefect, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.D_nonneg (E.fin v)
  unfold DegreeBound3
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.degree2 with hR | hR
  · have hDZero : d.D (E.eval2 (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [hDZero, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.degree2),
        ∑ ℓ ∈ s, A.localDefect ℓ (EvaluationDefects.ev 0 (e + 1)) (E.sectionSubmodule (e + 1)) * Real.log ℓ ≤
          (d.deg (E.sectionSubmodule e) - d.deg (E.sectionSubmodule (e + 1))) + d.deg ((E.eval2 (0, 1)).step ((E.degree2 : ℝ) - e)) +
            4 * sizeLogCost (4 * E.degree2) := fun e he => by
      have step := sum_local_defect_mul_log_le_deg_diff d E h₀ s e
      have exponent_le_vanishing_bound : sizeLogCost (2 * e + 2) ≤ sizeLogCost (4 * E.degree2) := sizeLogCost_mono (by have := Finset.mem_range.1 he; omega)
      linarith
    have hTelescope : ∑ e ∈ Finset.range (2 * E.degree2), (d.deg (E.sectionSubmodule e) - d.deg (E.sectionSubmodule (e + 1))) =
        d.deg (E.sectionSubmodule 0) - d.deg (E.sectionSubmodule (2 * E.degree2)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.degree2), d.deg ((E.eval2 (0, 1)).step ((E.degree2 : ℝ) - e)) =
        -d.D (E.eval2 (0, 1)) := by
      rw [sum_range_deg_step_eq_sum_Ioc, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hTelescope, steps, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have hEmptyBound := SupportReduction.degree_sections_lower_with_defects E d hR (e := 2 * E.degree2) (by omega) ∅
    simp only [Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at hEmptyBound
    have top := d.nonpos _ (word 0)
    have exponent_le_vanishing_bound := EvaluationDefects.tower_error_le hR (EvaluationDefects.one_le_height_of_totalRadius_pos E hR)
    linarith

end ArithmeticCore.E.IsAdmissibleZeta
