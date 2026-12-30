module

public import AbcConjecture.Foundations.Preliminaries.Probability.IntegratedTail

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AbcFoundations
namespace StopLoss

theorem tendsto_real_Ici {μ : Measure ℝ} [IsFiniteMeasure μ] (int : Integrable (fun a => a) μ) (b : ℝ) :
    Tendsto (fun ξ : ℝ => ξ * (∫ a, max (a - (b - ξ⁻¹)) 0 ∂μ - ∫ a, max (a - b) 0 ∂μ)) atTop
      (𝓝 (μ.real (Ici b))) := by
  simp only [← integral_sub (integrable_cut int _) (integrable_cut int _), ← integral_const_mul]
  rw [← integral_indicator_one measurableSet_Ici]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (.of_forall fun ξ => ?_) ?_
    (integrable_const 1) (.of_forall fun a => ?_)
  · exact (((integrable_cut int _).sub (integrable_cut int _)).const_mul ξ).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with ξ hξ
    refine .of_forall fun a => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hξ, ← mul_inv_cancel₀ hξ.ne']
    refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs _ _ _).trans_eq ?_) hξ.le
    rw [show a - (b - ξ⁻¹) - (a - b) = ξ⁻¹ by ring, abs_of_pos (inv_pos.2 hξ)]
  · refine tendsto_const_nhds.congr' ?_
    by_cases h : b ≤ a
    · filter_upwards [eventually_gt_atTop 0] with ξ hξ
      have := inv_pos.2 hξ
      rw [indicator_of_mem (mem_Ici.2 h), max_eq_left (by linarith), max_eq_left (by linarith),
        show a - (b - ξ⁻¹) - (a - b) = ξ⁻¹ by ring, mul_inv_cancel₀ hξ.ne', Pi.one_apply]
    · have gap : 0 < b - a := sub_pos.2 (not_le.1 h)
      filter_upwards [tendsto_inv_atTop_zero.eventually (gt_mem_nhds gap)] with ξ hξ
      rw [indicator_of_notMem (mem_Ici.not.2 h), max_eq_right (by linarith), max_eq_right (by linarith), sub_self,
        mul_zero]

theorem measure_ext {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : Integrable (fun a => a) μ)
    (hν : Integrable (fun a => a) ν) (h : ∀ r, ∫ a, max (a - r) 0 ∂μ = ∫ a, max (a - r) 0 ∂ν) : μ = ν :=
  Measure.ext_of_Ici _ _ fun b => (measureReal_eq_measureReal_iff).1 <|
    tendsto_nhds_unique (tendsto_real_Ici hμ b) (by simpa only [h] using tendsto_real_Ici hν b)

end StopLoss
end AbcFoundations
