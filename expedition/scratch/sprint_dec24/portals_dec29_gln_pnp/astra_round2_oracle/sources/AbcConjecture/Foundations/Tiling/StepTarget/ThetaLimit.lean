module

public import AbcConjecture.Foundations.Tiling.GaussianLevels

@[expose] public section

open Filter Topology ProbabilityTheory MeasureTheory
noncomputable section
namespace AbcFoundations.Tiling.StepTarget

theorem twoVal_eq (σ β : ℝ) : twoVal σ β 0 =
    Real.exp (σ ^ 2 / 2 + β) + ∫ z, max (1 - Real.exp (σ * z + β)) 0 ∂gaussianReal 0 1 := by
  have hint : Integrable (fun z => Real.exp (σ * z + β)) (gaussianReal 0 1) := by
    simpa only [Real.exp_add] using (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) σ).mul_const _
  have hmean : ∫ z, Real.exp (σ * z + β) ∂gaussianReal 0 1 = Real.exp (σ ^ 2 / 2 + β) := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) σ
    simp only [mgf, zero_mul, zero_add, NNReal.coe_one, one_mul] at h
    simp only [Real.exp_add, integral_mul_const, h]
  have hpos : Integrable (fun z => max (1 - Real.exp (σ * z + β)) 0) (gaussianReal 0 1) :=
    ((integrable_const 1).sub hint).pos_part
  rw [← hmean, ← integral_add hint hpos, twoVal]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  beta_reduce
  rw [Real.exp_monotone.map_max, Real.exp_zero]
  rcases le_total (Real.exp (σ * z + β)) 1 with h | h
  · simp [h]
  · simp [h]

theorem tendsto_theta (σ b : ℝ) :
    Tendsto (fun Ξ : ℕ => twoVal (Ξ * σ) (-(Ξ * b)) 0 - Real.exp (Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b)) atTop
      (𝓝 (1 - gaussianTail σ b)) := by
  have hm : MeasurableSet {z : ℝ | b ≤ σ * z} := measurableSet_le measurable_const (by fun_prop)
  have hlim : 1 - gaussianTail σ b = ∫ z, {z : ℝ | b ≤ σ * z}ᶜ.indicator 1 z ∂gaussianReal 0 1 := by
    rw [integral_indicator_one hm.compl, probReal_compl_eq_one_sub hm, gaussianTail]
  have hfun (Ξ : ℕ) : twoVal (Ξ * σ) (-(Ξ * b)) 0 - Real.exp (Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b) =
      ∫ z, max (1 - Real.exp (Ξ * σ * z + -(Ξ * b))) 0 ∂gaussianReal 0 1 := by
    rw [twoVal_eq, mul_pow, ← sub_eq_add_neg, add_sub_cancel_left]
  simp only [hfun, hlim]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun Ξ => by fun_prop) (integrable_const 1)
    (fun Ξ => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (Real.exp_pos _).le) zero_le_one
  · have harg (Ξ : ℕ) : Ξ * σ * z + -(Ξ * b) = Ξ * (σ * z - b) := by ring
    simp only [harg]
    by_cases hz : b ≤ σ * z
    · rw [Set.indicator_of_notMem (by simpa using hz)]
      refine tendsto_const_nhds.congr fun Ξ => (max_eq_right ?_).symm
      exact sub_nonpos.2 (Real.one_le_exp (mul_nonneg Ξ.cast_nonneg (sub_nonneg.2 hz)))
    · rw [Set.indicator_of_mem (by simpa using hz)]
      have h := Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.2 (not_le.1 hz)))
      simpa using (h.const_sub 1).max (tendsto_const_nhds (x := (0 : ℝ)))

theorem gaussianTail_lt_one {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : gaussianTail σ b < 1 := by
  have hm : MeasurableSet {z : ℝ | b ≤ σ * z} := measurableSet_le measurable_const (by fun_prop)
  rw [← sub_pos, gaussianTail, ← probReal_compl_eq_one_sub hm]
  refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
  have h0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  have hset : {z : ℝ | b ≤ σ * z}ᶜ = Set.Iio (b / σ) := by
    ext z
    simp [lt_div_iff₀' hσ]
  simp [hset] at h0

end AbcFoundations.Tiling.StepTarget
