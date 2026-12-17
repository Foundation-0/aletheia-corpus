/- Reading edition
Shows an integer 2×2 matrix of determinant one has height at least one, and bounds a
negated sum of index weights along evaluation rows by a degree plus n² log 2.
-/

import P.NumberFields.M.MatrixAndSectionDegreeEstimatesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace HeightSumEstimate

theorem one_le_matrix_height_of_det_one {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ matrixHeight t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    unfold matrixHeight at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h

theorem agreeOff {A : LocalExpansionData} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFiltration k R H N z) {s : A.CoordPolynomial}
    (hs : ∀ v, s ≠ N v) : C.E.IsAdapted ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.ratio_scalar_descends v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [LocalModels.Data2.ratio_scalar_descends, C.E.cast v, C.mappedLift v, intMatrixCast, ClassWordReduction.branchSpace, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem neg_sum_index_weight_le_deg (step : Lengths.TranslatedEvaluationDegreeBound) (zero : Lengths.EmptyCoordinateDegreeZero) {A : LocalExpansionData} {k : ℕ} (E : A.B.IntegralSupportData k)
    (s : A.CoordPolynomial) (hp : E.IsAdapted ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.indexWeight ((E.sectionSubmodule (j + 1)).map (evalRow ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (Lengths.shearedSections E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem log_one_add_two_mul_le {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith

end HeightSumEstimate

open HeightSumEstimate in
theorem box_estimates_of_component_bounds : Lengths.GenericFiberFiniteIntegerStep → Lengths.GenericFiberDegreeSum → Lengths.EmptyCoordinateDegreeZero → Lengths.TranslatedEvaluationDegreeBound →
    Lengths.SymPowTranslationDegreeBound → Lengths.SectionDegreeWithDefectsLowerBound → HeightSumEstimate := by
  intro fiber sum zero step taylor hAuxEstimate A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := agreeOff C hs
  have hR : C.E.degree2 = k * R := by simp [LocalModels.Data2.degree2, C.range]
  have hx : (C.E.degree2 : ℝ) = k * R := by exact_mod_cast hR
  rw [LocalExpansionData.SaturatedFiltration.eval2, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.D_nonneg (C.component2 v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.degree2 with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, boxErrorTerm, hk]
    simpa using hD
  · have hStepEstimate := neg_sum_index_weight_le_deg step zero C.E s hp (2 * C.E.degree2)
    have hw : A.B.toEquivariantModel.Generated (C.E.sectionSubmodule (2 * C.E.degree2)) :=
      (C.E.word_saturatedFamily_and_sections (fun v => (C.E.fin v).2) (2 * C.E.degree2) (2 * C.E.degree2)).2
    have hTaylorEstimate := taylor A s (2 * C.E.degree2) (C.E.sectionSubmodule (2 * C.E.degree2)) hw
    have hEmptySetEstimate := hAuxEstimate A C.E (2 * C.E.degree2) ∅ h1 (by omega)
    simp only [C.component2, C.H_eq_map_weight, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at hEmptySetEstimate
    unfold Lengths.shearedSections at hStepEstimate
    push_cast at hStepEstimate hTaylorEstimate hEmptySetEstimate
    rw [hx] at hStepEstimate hTaylorEstimate hEmptySetEstimate
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra hNonzero
      rw [not_nonempty_iff] at hNonzero
      simp [LocalModels.Data2.degree2] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (one_le_matrix_height_of_det_one (C.E.one v)).trans (C.H_eq_map_weight ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have hLogTwoLower := Real.log_two_gt_d9
    have hKRBound := log_one_add_two_mul_le (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold boxErrorTerm
    nlinarith

end ArithmeticCore.NumberFields.BoxEstimates
