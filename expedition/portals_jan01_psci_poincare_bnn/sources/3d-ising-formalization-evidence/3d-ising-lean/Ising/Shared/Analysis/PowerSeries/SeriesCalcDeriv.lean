import Ising.Shared.Analysis.PowerSeries.SeriesCalc

/-!
# Derivatives, Taylor coefficients and the identity principle for `seriesSum`
-/

open scoped Polynomial Topology

namespace Ising3D

/-- A radius strictly between `‖z‖` and `1 / R`. -/
theorem exists_radius_between {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ * R < 1) :
    ∃ r : ℝ, ‖z‖ < r ∧ r * R < 1 := by
  rcases hR.eq_or_lt with h | h
  · exact ⟨‖z‖ + 1, by linarith, by rw [← h, mul_zero]; exact one_pos⟩
  · refine ⟨(‖z‖ + 1 / R) / 2, ?_, ?_⟩
    · have : ‖z‖ < 1 / R := by rwa [lt_div_iff₀ h]
      linarith
    · have : (‖z‖ + 1 / R) / 2 * R = (‖z‖ * R + 1) / 2 := by
        field_simp
      rw [this]
      linarith

/-- The disc `‖w‖ R < 1` is a neighbourhood of `0`. -/
theorem disc_mem_nhds_zero (R : ℝ) : {w : ℂ | ‖w‖ * R < 1} ∈ 𝓝 (0 : ℂ) :=
  (isOpen_lt (continuous_norm.mul continuous_const) continuous_const).mem_nhds (by simp)

/-- Termwise differentiation inside the disc of convergence. -/
theorem hasDerivAt_seriesSum {P : PowerSeries ℂ} {R : ℝ} (hR : 0 ≤ R) (hP : GeomBounded P R)
    {z : ℂ} (hz : ‖z‖ * R < 1) :
    HasDerivAt (seriesSum P) (seriesSum (PowerSeries.derivative P) z) z := by
  obtain ⟨r, hzr, hrR⟩ := exists_radius_between hR hz
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hrn : ‖(r : ℂ)‖ * R < 1 := by
    rwa [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hu : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n P‖ * n * r ^ (n - 1) := by
    refine (summable_nat_add_iff 1).mp ?_
    refine (summable_norm_seriesSum hR (geomBounded_derivative hR hP) hrn).congr fun n ↦ ?_
    rw [PowerSeries.coeff_derivative, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, Nat.add_sub_cancel]
    have hn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      exact_mod_cast Complex.norm_natCast (n + 1)
    rw [hn]
    push_cast
    ring
  have hmem : z ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.mpr hzr
  have key := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) r) (y₀ := z)
    (g := fun n w ↦ PowerSeries.coeff n P * w ^ n)
    (g' := fun n w ↦ PowerSeries.coeff n P * (n * w ^ (n - 1))) hu Metric.isOpen_ball
    (convex_ball 0 r).isPreconnected (fun n w _ ↦ (hasDerivAt_pow n w).const_mul _)
    (fun n w hw ↦ ?_) hmem (summable_norm_seriesSum hR hP hz).of_norm hmem
  · have hd : Summable fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.derivative P) * z ^ n :=
      (summable_norm_seriesSum hR (geomBounded_derivative hR hP) hz).of_norm
    have hc : ∀ n : ℕ, PowerSeries.coeff n (PowerSeries.derivative P) * z ^ n =
        PowerSeries.coeff (n + 1) P * (((n + 1 : ℕ) : ℂ) * z ^ (n + 1 - 1)) := by
      intro n
      rw [PowerSeries.coeff_derivative, Nat.add_sub_cancel]
      push_cast
      ring
    have heq : seriesSum (PowerSeries.derivative P) z =
        ∑' n : ℕ, PowerSeries.coeff n P * (n * z ^ (n - 1)) := by
      rw [tsum_eq_zero_add' (hd.congr hc)]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
      exact tsum_congr hc
    rw [heq]
    exact key
  · rw [mem_ball_zero_iff] at hw
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, mul_assoc]
    gcongr

/-- The sum of `θ P` is `(1 - z²)` times the derivative of the sum of `P`. -/
theorem seriesSum_thetaOp {P : PowerSeries ℂ} {R : ℝ} (hR : 1 ≤ R) (hP : GeomBounded P R)
    {z : ℂ} (hz : ‖z‖ * R < 1) :
    seriesSum (thetaOp P) z = (1 - z ^ 2) * deriv (seriesSum P) z := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hpoly : (1 - PowerSeries.X ^ 2 : PowerSeries ℂ) =
      ((1 - Polynomial.X ^ 2 : ℂ[X]) : PowerSeries ℂ) := by
    simp
  rw [thetaOp, hpoly, seriesSum_mul hR0 (geomBounded_polynomial _ R hR)
    (geomBounded_derivative hR0 hP) hz, seriesSum_polynomial,
    (hasDerivAt_seriesSum hR0 hP hz).deriv]
  simp

/-- The sum of a series at `0` is its constant coefficient. -/
theorem seriesSum_zero (P : PowerSeries ℂ) : seriesSum P 0 = PowerSeries.coeff 0 P := by
  unfold seriesSum
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, mul_zero]

/-- The Taylor coefficients at `0` of the sum are the coefficients of the series. -/
theorem iteratedDeriv_seriesSum_zero {P : PowerSeries ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hP : GeomBounded P R) (n : ℕ) :
    iteratedDeriv n (seriesSum P) 0 = (n.factorial : ℂ) * PowerSeries.coeff n P := by
  induction n generalizing P with
  | zero => simp [seriesSum_zero]
  | succ n ih =>
    have hev : deriv (seriesSum P) =ᶠ[𝓝 0] seriesSum (PowerSeries.derivative P) :=
      Filter.eventually_of_mem (disc_mem_nhds_zero R) fun w hw ↦
        (hasDerivAt_seriesSum hR hP hw).deriv
    rw [iteratedDeriv_succ', (hev.iteratedDeriv n).eq_of_nhds,
      ih (geomBounded_derivative hR hP), PowerSeries.coeff_derivative, Nat.factorial_succ]
    push_cast
    ring

/-- The sum of a geometrically bounded series is analytic at `0`. -/
theorem analyticAt_seriesSum {P : PowerSeries ℂ} {R : ℝ} (hR : 0 ≤ R) (hP : GeomBounded P R) :
    AnalyticAt ℂ (seriesSum P) 0 :=
  DifferentiableOn.analyticAt (fun _ hw ↦
    (hasDerivAt_seriesSum hR hP hw).differentiableAt.differentiableWithinAt)
    (disc_mem_nhds_zero R)

/-- **Identity principle.** A geometrically bounded series whose sum vanishes on a real interval
`(0, δ)` is the zero series. -/
theorem eq_zero_of_seriesSum_eq_zero {P : PowerSeries ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hP : GeomBounded P R) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ x : ℝ, 0 < x → x < δ → seriesSum P (x : ℂ) = 0) : P = 0 := by
  have htend : Filter.Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun x hx ↦ ?_⟩
    · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · exact Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt hx))
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), seriesSum P w = 0 := by
    refine htend.frequently (Filter.Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT hδ] with x hx using h x hx.1 hx.2
  have hzero : seriesSum P =ᶠ[𝓝 0] fun _ ↦ 0 :=
    (analyticAt_seriesSum hR hP).frequently_zero_iff_eventually_zero.mp hfreq
  ext n
  have hn := iteratedDeriv_seriesSum_zero hR hP n
  rw [(hzero.iteratedDeriv n).eq_of_nhds, iteratedDeriv_const] at hn
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  split_ifs at hn with h0
  · subst h0
    simpa using hn.symm
  · rw [map_zero]
    exact (mul_eq_zero.mp hn.symm).resolve_left hfac

end Ising3D
