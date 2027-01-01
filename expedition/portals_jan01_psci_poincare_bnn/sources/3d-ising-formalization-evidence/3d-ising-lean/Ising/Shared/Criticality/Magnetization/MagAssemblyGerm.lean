import Ising.Shared.Criticality.MagnetizationGerm.Main
import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.Definitions

/-!
# The low-temperature germ of the magnetization as the Taylor series of its continuation

Let `g` be real-analytic near `[0, u_c)`, `u_c = e^{-4β_c}`, and equal to the spontaneous
magnetization in the variable `u = e^{-4β}` on `(0, u_c)` (the hypotheses of statement C34).
By `magGerm_exists` the magnetization is, on some `(0, r)`, the sum of a power series with
integer coefficients `c k` satisfying `|c k| r^k ≤ 2`. This file shows that the rational power
series `P = Σ c_k X^k`

* is a G-series (`magAssembly_gseries_of_int`: integer coefficients with a geometric bound),
* is the Taylor series of `g` at `0` (`magAssembly_hasFPowerSeriesAt_of_hasSum`: the sum of the
  series is analytic at `0` and agrees with the analytic function `g` on a right neighbourhood
  of `0`, hence near `0` by the identity theorem),

and packages both facts as `magAssembly_exists_germ`.
-/

open Filter Topology

namespace Ising3D

/-- **Integer coefficients with a geometric bound give a G-series.** If `c k ∈ ℤ` and
`|c k| r^k ≤ C` for some `r > 0`, then `Σ c_k X^k ∈ ℚ⟦X⟧` is a G-series: with
`A = max (max C 1) (1 / r)` the coefficients are bounded by `A^{n+1}`, and `1` is a common
denominator. -/
theorem magAssembly_gseries_of_int (c : ℕ → ℤ) (r C : ℝ) (hr : 0 < r)
    (hc : ∀ k, |(c k : ℝ)| * r ^ k ≤ C) :
    AckGSeries (PowerSeries.mk fun k ↦ (c k : ℚ)) := by
  have hA1 : (1 : ℝ) ≤ max (max C 1) (1 / r) := (le_max_right C 1).trans (le_max_left _ _)
  have hAC : C ≤ max (max C 1) (1 / r) := (le_max_left C 1).trans (le_max_left _ _)
  have hAr : 1 / r ≤ max (max C 1) (1 / r) := le_max_right _ _
  have hC0 : 0 ≤ C := (mul_nonneg (abs_nonneg _) (pow_nonneg hr.le 0)).trans (hc 0)
  refine ⟨max (max C 1) (1 / r), fun n ↦ ⟨?_, 1, one_pos, ?_, fun k _ ↦ ⟨c k, ?_⟩⟩⟩
  · rw [PowerSeries.coeff_mk, Rat.cast_intCast]
    have hrn : (0 : ℝ) < r ^ n := pow_pos hr n
    have h1 : |(c n : ℝ)| = |(c n : ℝ)| * r ^ n * (1 / r) ^ n := by
      rw [mul_assoc, ← mul_pow, mul_one_div_cancel hr.ne', one_pow, mul_one]
    have h2 : (1 / r) ^ n ≤ max (max C 1) (1 / r) ^ n :=
      pow_le_pow_left₀ (by positivity) hAr n
    calc |(c n : ℝ)| = |(c n : ℝ)| * r ^ n * (1 / r) ^ n := h1
      _ ≤ C * (1 / r) ^ n := mul_le_mul_of_nonneg_right (hc n) (by positivity)
      _ ≤ max (max C 1) (1 / r) * max (max C 1) (1 / r) ^ n :=
          mul_le_mul hAC h2 (by positivity) (by positivity)
      _ = max (max C 1) (1 / r) ^ (n + 1) := by ring
  · rw [Nat.cast_one]
    exact one_le_pow₀ hA1
  · rw [PowerSeries.coeff_mk, Nat.cast_one, one_mul]

/-- A real power series whose coefficients satisfy `|s k| r^k ≤ C`, `r > 0`, has radius of
convergence at least `r`. -/
theorem magAssembly_le_radius (s : ℕ → ℝ) (r C : ℝ) (hr : 0 < r)
    (hs : ∀ k, |s k| * r ^ k ≤ C) :
    ENNReal.ofReal r ≤ (FormalMultilinearSeries.ofScalars ℝ s).radius := by
  rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
  refine FormalMultilinearSeries.le_radius_of_bound _ C fun k ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, NNReal.coe_mk]
  exact hs k

/-- If `|s k| r^k ≤ C` with `r > 0`, the function `u ↦ Σ_k s_k u^k` has the power series
`Σ s_k u^k` at `0`. -/
theorem magAssembly_hasFPowerSeriesAt_tsum (s : ℕ → ℝ) (r C : ℝ) (hr : 0 < r)
    (hs : ∀ k, |s k| * r ^ k ≤ C) :
    HasFPowerSeriesAt (fun u : ℝ ↦ ∑' k : ℕ, s k * u ^ k)
      (FormalMultilinearSeries.ofScalars ℝ s) 0 := by
  have hr' : (0 : ENNReal) < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
  have h := ((FormalMultilinearSeries.ofScalars ℝ s).hasFPowerSeriesOnBall
    (hr'.trans_le (magAssembly_le_radius s r C hr hs))).hasFPowerSeriesAt
  have hsum : (FormalMultilinearSeries.ofScalars ℝ s).sum =
      fun u : ℝ ↦ ∑' k : ℕ, s k * u ^ k := by
    funext t
    exact FormalMultilinearSeries.ofScalars_sum_eq _ t
  rwa [hsum] at h

/-- **Identity theorem at `0` from a one-sided expansion.** Let `g` be real-analytic at `0`,
let `|s k| r^k ≤ C` with `r > 0`, and suppose `g(u) = Σ_k s_k u^k` for `0 < u < δ`. Then
`Σ s_k u^k` is the Taylor series of `g` at `0`. -/
theorem magAssembly_hasFPowerSeriesAt_of_hasSum (g : ℝ → ℝ) (hg : AnalyticAt ℝ g 0)
    (s : ℕ → ℝ) (r C δ : ℝ) (hr : 0 < r) (hs : ∀ k, |s k| * r ^ k ≤ C) (hδ : 0 < δ)
    (hsum : ∀ u ∈ Set.Ioo 0 δ, HasSum (fun k ↦ s k * u ^ k) (g u)) :
    HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ s) 0 := by
  have hf := magAssembly_hasFPowerSeriesAt_tsum s r C hr hs
  have hfreq : ∃ᶠ u in 𝓝[≠] (0 : ℝ), (∑' k : ℕ, s k * u ^ k) = g u := by
    have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), (∑' k : ℕ, s k * u ^ k) = g u := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with u hu using (hsum u hu).tsum_eq
    exact (hev.filter_mono le_rfl).frequently.filter_mono
      (nhdsWithin_mono _ fun x hx ↦ ne_of_gt hx)
  exact hf.congr ((hf.analyticAt.frequently_eq_iff_eventually_eq hg).1 hfreq)

/-- **The germ of the magnetization.** Under the continuation hypotheses of C34 (`g` analytic
near `[0, u_c)` and equal to the magnetization on `(0, u_c)`, `u_c = e^{-4β_c}`), there is a
G-series `P ∈ ℚ⟦X⟧` (with integer coefficients) which is the Taylor series of `g` at `0`. -/
theorem magAssembly_exists_germ (g : ℝ → ℝ)
    (hg : AnalyticOnNhd ℝ g (Set.Ico 0 (Real.exp (-4 * criticalCoupling))))
    (hgM : ∀ u ∈ Set.Ioo 0 (Real.exp (-4 * criticalCoupling)),
      g u = magnetizationOfActivity u) :
    ∃ P : PowerSeries ℚ, AckGSeries P ∧ HasFPowerSeriesAt g
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ ((PowerSeries.coeff n P : ℚ) : ℝ)) 0 := by
  obtain ⟨c, r, hr, hc, hsum⟩ := magGerm_exists
  have huc : 0 < Real.exp (-4 * criticalCoupling) := Real.exp_pos _
  refine ⟨PowerSeries.mk fun k ↦ (c k : ℚ), magAssembly_gseries_of_int c r 2 hr hc, ?_⟩
  have hcoe : (fun n ↦ ((PowerSeries.coeff n (PowerSeries.mk fun k ↦ (c k : ℚ)) : ℚ) : ℝ)) =
      fun n ↦ (c n : ℝ) := by
    funext n
    rw [PowerSeries.coeff_mk, Rat.cast_intCast]
  rw [hcoe]
  refine magAssembly_hasFPowerSeriesAt_of_hasSum g (hg 0 ⟨le_rfl, huc⟩) _ r 2
    (min r (Real.exp (-4 * criticalCoupling))) hr hc (lt_min hr huc) fun u hu ↦ ?_
  rw [hgM u ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩]
  exact hsum u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩

end Ising3D
