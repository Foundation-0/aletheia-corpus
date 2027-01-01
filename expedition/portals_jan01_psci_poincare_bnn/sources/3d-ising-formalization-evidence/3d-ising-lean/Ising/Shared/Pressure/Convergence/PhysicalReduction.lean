import Ising.Shared.Foundations.CriticalPoint
import Ising.Shared.Pressure.Convergence.IsoPressureSeries
import Ising.Shared.Pressure.Convergence.IsoCoeffBound
import Ising.Shared.DifferentialEquations.Linear.TranscendentalSingularity
import Ising.Shared.Isotropic.Coupling.KSeriesValues
import Ising.Shared.Analysis.Convergence.RadiusOfBound

/-!
# The target reduced to named inputs, in the vocabulary of `Challenge_full.lean`
-/

open scoped Topology

open Filter

namespace Ising3D

/-- The real power series with the coefficients of the isotropic series has radius of
convergence at least `1/200`. -/
theorem ofReal_le_radius_isotropic_real :
    ENNReal.ofReal (1 / 200) ≤ (FormalMultilinearSeries.ofScalars ℝ
      fun n ↦ ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)).radius := by
  rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num : (0 : ℝ) ≤ 1 / 200)]
  refine FormalMultilinearSeries.le_radius_of_bound _ (24 * 729) fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, NNReal.coe_mk]
  have hcube : ((2 * n + 1 : ℕ) : ℝ) ^ 3 ≤ 729 * 2 ^ n := by
    exact_mod_cast odd_cube_le_mul_two_pow n
  push_cast at hcube
  have hpow : (100 : ℝ) ^ n * (1 / 200) ^ n * 2 ^ n = 1 := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  have hpos : (0 : ℝ) ≤ (1 / 200) ^ n := by positivity
  calc |((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)| * (1 / 200) ^ n
      ≤ 24 * (2 * n + 1) ^ 3 * 100 ^ n * (1 / 200) ^ n :=
        mul_le_mul_of_nonneg_right (abs_coeff_isotropicSeries_le n) hpos
    _ ≤ 24 * (729 * 2 ^ n) * 100 ^ n * (1 / 200) ^ n := by gcongr
    _ = 24 * 729 * (100 ^ n * (1 / 200) ^ n * 2 ^ n) := by ring
    _ = 24 * 729 := by rw [hpow, mul_one]

/-- The sum `t ↦ Σ aₙ tⁿ` of the isotropic series has the isotropic series as power series on the
ball of radius `1/200` around `0`. -/
theorem hasFPowerSeriesOnBall_isotropic_real :
    HasFPowerSeriesOnBall
      (fun t : ℝ ↦ ∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * t ^ n)
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ))
      0 (ENNReal.ofReal (1 / 200)) := by
  have hr : (0 : ENNReal) < ENNReal.ofReal (1 / 200) := ENNReal.ofReal_pos.mpr (by norm_num)
  have h := ((FormalMultilinearSeries.ofScalars ℝ fun n ↦
    ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)).hasFPowerSeriesOnBall
      (hr.trans_le ofReal_le_radius_isotropic_real)).mono hr ofReal_le_radius_isotropic_real
  have hsum : (FormalMultilinearSeries.ofScalars ℝ fun n ↦
      ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)).sum =
      fun t : ℝ ↦ ∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * t ^ n := by
    funext t
    exact FormalMultilinearSeries.ofScalars_sum_eq _ t
  rwa [hsum] at h

/-- The sum of the isotropic series is real-analytic at every `t` with `|t| < 1/200`. -/
theorem analyticAt_isotropic_real {t : ℝ} (ht : |t| < 1 / 200) :
    AnalyticAt ℝ
      (fun t : ℝ ↦ ∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * t ^ n) t := by
  apply hasFPowerSeriesOnBall_isotropic_real.analyticAt_of_mem
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ht

/-- On `[0, 1/100)` the reduced physical pressure is the sum of the isotropic high-temperature
series. -/
theorem reducedPressure_eq_series (t : ℝ) (ht0 : 0 ≤ t) (ht : t < 1 / 100) :
    reducedPressure t =
      ∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * t ^ n := by
  have hy0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hy1 : Real.sqrt t < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have htanh : Real.tanh (Real.artanh (Real.sqrt t)) = Real.sqrt t :=
    Real.tanh_artanh ⟨by linarith, hy1⟩
  have hsq : Real.tanh (Real.artanh (Real.sqrt t)) ^ 2 = t := by
    rw [htanh, Real.sq_sqrt ht0]
  have hlog := neg_log_one_sub_tanh_sq (Real.artanh (Real.sqrt t))
  rw [hsq] at hlog
  have hiso := isoPressure_eq_series (Real.artanh (Real.sqrt t)) (by rw [hsq]; exact ht)
  rw [hsq] at hiso
  rw [reducedPressure, hiso]
  linarith

/-- `H-sing_L` forces `t_c > 0`. -/
theorem criticalT_pos_of_hSingL (hsing : HSingL) : 0 < criticalT := by
  have h0 : 0 ≤ criticalT := sq_nonneg _
  refine lt_of_le_of_ne h0 fun h ↦ hsing ⟨_, ?_, Eventually.of_forall fun _ ↦ rfl⟩
  intro x hx
  rw [← h, Set.Icc_self, Set.mem_singleton_iff] at hx
  subst hx
  exact analyticAt_isotropic_real (by norm_num)

/-- **Route 2, claim A of the handoff, in physical terms.** Assume that the reduced physical
pressure is real-analytic on `(0, t_c)` (Ott's theorem), that the high-temperature germ cannot be
continued analytically to `[0, t_c]` (`H-sing_L`, open) and that `t_c = tanh² K_c` is
transcendental (open). Then the isotropic series `p` is not D-finite. -/
theorem isotropicSeries_not_isDFinite_of_hSingL_of_transcendental_criticalT
    (hOtt : AnalyticOnNhd ℝ reducedPressure (Set.Ioo 0 criticalT))
    (hsing : HSingL) (hT : Transcendental ℚ criticalT) :
    ¬ IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) := by
  have hs := criticalT_pos_of_hSingL hsing
  set S : ℝ → ℝ :=
    fun t ↦ ∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * t ^ n
  set g : ℝ → ℝ := fun t ↦ if t < 1 / 200 then S t else reducedPressure t
  have hgS : ∀ t : ℝ, t < 1 / 200 → g t = S t := fun t ht ↦ by
    simp only [g, ht, ↓reduceIte]
  have hgR : ∀ t : ℝ, 0 < t → g t = reducedPressure t := by
    intro t ht
    by_cases h : t < 1 / 200
    · rw [hgS t h]
      exact (reducedPressure_eq_series t ht.le (by linarith)).symm
    · simp only [g, h, ↓reduceIte]
  have hgS_nhds : ∀ t₀ : ℝ, t₀ < 1 / 200 → S =ᶠ[𝓝 t₀] g := fun t₀ h ↦ by
    filter_upwards [Iio_mem_nhds h] with t ht using (hgS t ht).symm
  have hgR_nhds : ∀ t₀ : ℝ, 0 < t₀ → reducedPressure =ᶠ[𝓝 t₀] g := fun t₀ h ↦ by
    filter_upwards [Ioi_mem_nhds h] with t ht using (hgR t ht).symm
  have hg : AnalyticOnNhd ℝ g (Set.Ico 0 criticalT) := by
    intro t ht
    by_cases h : t < 1 / 200
    · exact (analyticAt_isotropic_real (by rw [abs_of_nonneg ht.1]; exact h)).congr
        (hgS_nhds t h)
    · have ht0 : 0 < t := by linarith [not_lt.mp h]
      exact (hOtt t ⟨ht0, ht.2⟩).congr (hgR_nhds t ht0)
  have hgerm : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ
      fun n ↦ ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)) 0 :=
    hasFPowerSeriesOnBall_isotropic_real.hasFPowerSeriesAt.congr (hgS_nhds 0 (by norm_num))
  refine isotropicSeries_not_isDFinite_of_transcendental_singularity criticalT hs hT g hg hgerm ?_
  rintro ⟨g', hg', heq⟩
  refine hsing ⟨g', hg', ?_⟩
  have h1 : AnalyticAt ℝ g' 0 := hg' 0 ⟨le_rfl, hs.le⟩
  have h2 : AnalyticAt ℝ S 0 := analyticAt_isotropic_real (by norm_num)
  rw [← h1.frequently_eq_iff_eventually_eq h2]
  refine Frequently.filter_mono ?_ (nhdsWithin_mono _ (s := Set.Ioi 0) fun x hx ↦
    Set.mem_compl_singleton_iff.mpr (ne_of_gt hx))
  refine Eventually.frequently ?_
  have hm : (0 : ℝ) < min criticalT (1 / 200) := lt_min hs (by norm_num)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hm)] with x hx0 hx
  have hx0' : 0 ≤ x := le_of_lt hx0
  rw [heq ⟨hx0', hx.trans_le (min_le_left _ _)⟩, hgS x (hx.trans_le (min_le_right _ _))]

end Ising3D
