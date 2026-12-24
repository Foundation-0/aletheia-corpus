/- Reading edition
Bounds the volume of evaluation rows at successive stages of an adapted filtration for a
coprime integer pair, including a Laurent-corrected variant, and sums them into a global
inequality involving local valuation pairings.
-/

module
public import P.Auxiliary.F.FrobeniusLiftLocalDefectBoundsPart2
public import P.Auxiliary.I.IntegralEvaluationAndLaurentBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace IntegralEvaluation
open ArithmeticModel LocalModels
variable {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ} (E : IntegralSupportData A k) {p : ℤ × ℤ} (ν : LocalPointData A) {𝔓 : Fin k → Finset Nat.Primes}

theorem combined_span_mono (hc : IsCoprime p.1 p.2) (hp : E.IsAdapted (intPairToRat p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (j : ℕ) :
    d.adjustedDegree2 ν (E.sectionSubmodule (j + 1)) - d.adjustedDegree2 ν (E.sectionSubmodule j) + FiniteRankModel.size2 (E.sectionSubmodule j) * ht p - 2 * sizeLogCost (2 * j + 1) +
      (∑ v, (E.R v - (E.z v).mean2) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
        FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) -
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.localHeight ℓ ((E.eval2 (intPairToRat p)).step (E.degree2 - j))
        ((A.pl ℓ).nu2 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) -
      d.volume3 (E.sectionSubmodule (j + 1)) (evalRow p (j + 1)) ≤ d.adjustedDegree2 ν ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) := by
  have hw := ArithmeticModel.generated_sections_of_finite_basic E.toData2 E.fin
  have hvol := d.adjustedDegree_add_defects_le_volume ν (evalRow p (j + 1)) (hw (j + 1)) _
    ((Finset.disjoint_biUnion_left Finset.univ _ _).2 fun v _ => hν v)
  rw [eval_kernel_eq_shift_image E hp j, eval_image_eq_step E hp j, Finset.sum_biUnion fun v _ w _ hvw => hd hvw] at hvol
  have hτ : (∑ v, (E.R v - (E.z v).mean2) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
      FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) - ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.localHeight ℓ ((E.eval2 (intPairToRat p)).step
        (E.degree2 - j)) ((A.pl ℓ).nu2 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.localDefect ℓ (evalRow p (j + 1)) (E.sectionSubmodule (j + 1)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun ℓ _ => ?_
    have h := eval_image_eq_step E hp j ▸ local_defect_lower_bound2 ℓ E d hp v (j + 1)
    nlinarith [Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)]
  linarith [adjusted_degree_shift_matrix_le d ν hc (hw j)]

theorem val_sum_le_log_card (hc : IsCoprime p.1 p.2) (hp : E.IsAdapted (intPairToRat p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.degree2, d.volume3 (E.sectionSubmodule (j + 1)) (evalRow p (j + 1)) ≤
      j * ht p * FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) + V j + 3 * sizeLogCost (4 * E.degree2 + 1)) :
    d.adjustedDegree2 ν (E.sectionSubmodule (2 * E.degree2)) + ht p * (norm2 (E.eval2 (intPairToRat p)) ^ 2 - E.degree2 ^ 2) +
      (E.degree2 + (E.eval2 (intPairToRat p)).mean2) * ∑ v, (E.R v - (E.z v).mean2) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ -
      200 * E.degree2 ^ 2 * Real.log (2 * E.degree2) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) + ∑ j ∈ Finset.range (2 * E.degree2), V j -
      d.adjustedD ν (E.eval2 (intPairToRat p)) := by
  set G := ∑ v, (E.R v - (E.z v).mean2) * ∑ ℓ ∈ 𝔓 v, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ
  set B : ℕ → ℝ := fun j => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.localHeight ℓ ((E.eval2 (intPairToRat p)).step (E.degree2 - j))
    ((A.pl ℓ).nu2 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v))
  have hsum := Finset.sum_le_sum fun j (hj : j ∈ Finset.range (2 * E.degree2)) => show d.adjustedDegree2 ν (E.sectionSubmodule (j + 1)) -
      d.adjustedDegree2 ν (E.sectionSubmodule j) + ht p * (FiniteRankModel.size2 (E.sectionSubmodule j) - j * FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step (E.degree2 - j))) +
      G * FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) - B j - V j - 5 * sizeLogCost (4 * E.degree2 + 1) ≤
        d.adjustedDegree2 ν ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) by
    have hj := Finset.mem_range.1 hj
    linarith [combined_span_mono d E ν hc hp hd hν j, hV j hj, sizeLogCost_mono (show 2 * j + 1 ≤ 4 * E.degree2 + 1 by omega)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => d.adjustedDegree2 ν (E.sectionSubmodule j)), ← Finset.sum_sub_distrib,
    sum_section_dim_sub_eq_norm_sq_sub E hp, sum_rank_steps_eq (supportFiltration_eval_boundedBy E hp), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hD := d.adjustedD_eq_neg_sum ν (ArithmeticModel.finite_basic_data_fiber E.toData2 E.fin (intPairToRat p)) (supportFiltration_eval_boundedBy E hp)
  rw [sum_Ioc_eq_sum_range_reverse E.degree2 (fun a => d.adjustedDegree2 ν ((E.eval2 (intPairToRat p)).step a))] at hD
  have h0 : d.adjustedDegree2 ν (E.sectionSubmodule 0) = 0 := (congrArg _ (SubmoduleModel.Sub.eq_of_isEmpty (E.sectionSubmodule 0) ⊥)).trans (d.adjustedDegree_bot ν)
  have hB : ∑ j ∈ Finset.range (2 * E.degree2), B j = ∑ v, ∑ ℓ ∈ 𝔓 v, A.localValuationPairing ℓ (E.u v p) (E.eval2 (intPairToRat p)) (E.z v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => (Finset.sum_comm).trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [← Finset.mul_sum, ArithmeticModel.localValuationPairing, ArithmeticModel.local_b_eq_sum_height ℓ (supportFiltration_eval_boundedBy E hp) _ ((A.pl ℓ).center_properties _ (E.z v)).2.1,
      sum_Ioc_eq_sum_range_reverse E.degree2 (fun a => A.localHeight ℓ ((E.eval2 (intPairToRat p)).step a) _)]
  have hm := tower_error_le E.degree2
  push_cast at hm hsum
  linarith

theorem eval_volume_le (hc : IsCoprime p.1 p.2) (hp : E.IsAdapted (intPairToRat p)) {j : ℕ} (hj : j < 2 * E.degree2) :
    d.volume3 (E.sectionSubmodule (j + 1)) (evalRow p (j + 1)) ≤
      j * ht p * FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) + 0 + 3 * sizeLogCost (4 * E.degree2 + 1) := by
  have h := volume_eval_row_le_height d hc (ArithmeticModel.generated_sections_of_finite_basic E.toData2 E.fin (j + 1))
  rw [eval_image_eq_step E hp j] at h
  linarith [sizeLogCost_mono (show j + 2 ≤ 4 * E.degree2 + 1 by omega), sizeLogCost_nonneg (j + 2)]

theorem eval_volume_le_with_laurent (hp : E.IsAdapted (intPairToRat p)) {v : Fin k} (hWitness : E.mappedLift v = 1) (h : p.1.natAbs < p.2.natAbs) {j : ℕ}
    (hj : j < 2 * E.degree2) :
    d.volume3 (E.sectionSubmodule (j + 1)) (evalRow p (j + 1)) ≤ j * ht p * FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) +
      (d.restrictedVolume (stepTensor (E.z v) (E.R v)) (laurentEvaluation (p.2 / p.1) (E.R v)) ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) -
        FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) * (E.R v * Real.log |((p.2 / p.1 : ℚ) : ℝ)|)) +
      3 * sizeLogCost (4 * E.degree2 + 1) := by
  have h₀ : p.1 ≠ 0 := by simpa [IntegralSupportData.u, hWitness] using u_ne_zero_of_adapted E hp v
  have hle := volume_eval_row_le_laurent_bound d h₀ h (E.fin v) (E.int v)
    (ArithmeticModel.generated_sections_of_finite_basic E.toData2 E.fin (j + 1)) (sections_le_step_sum_of_identity E hWitness (j + 1))
  rw [eval_image_eq_step E hp j] at hle
  have hR : E.R v ≤ E.degree2 := Finset.single_le_sum (fun w _ => Nat.zero_le (E.R w)) (Finset.mem_univ v)
  linarith [sizeLogCost_mono (show 2 * E.R v + 1 + (j + 1) ≤ 4 * E.degree2 + 1 by omega)]

theorem sum_restrictedVolume_sub_eq_correction {y : A.M.F} {R' : ℕ} (hy : IsIntegerStep y R') (z : A.M.F) (R : ℕ) (x : ℚ) :
    ∑ j ∈ Finset.range (2 * R'), (d.restrictedVolume (stepTensor z R) (laurentEvaluation x R) (y.step (R' - j)) -
      FiniteRankModel.size2 (y.step (R' - j)) * (R * Real.log |(x : ℝ)|)) =
    d.laurentVolumeCorrection y z R' R x - (R' + y.mean2) * ((R - z.mean2) * Real.log |(x : ℝ)|) := by
  rw [DegreeTheory.laurentVolumeCorrection, sum_Ioc_eq_sum_range_reverse R' (fun a => d.restrictedVolume (stepTensor z R) (laurentEvaluation x R) (y.step a) -
      FiniteRankModel.size2 (y.step a) * (z.mean2 * Real.log |(x : ℝ)|)), ← sum_rank_steps_eq hy, Finset.sum_mul,
    eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end IntegralEvaluation
end AuxiliaryTheory
