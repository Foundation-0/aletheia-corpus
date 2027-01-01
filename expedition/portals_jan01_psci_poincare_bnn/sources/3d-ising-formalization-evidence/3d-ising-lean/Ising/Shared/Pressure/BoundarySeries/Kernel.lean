import Ising.Shared.Foundations.Prelude

/-!
# Boundary series: the Taylor remainder of `log (1 - z)` on the unit circle

For a point `z ≠ 1` of the unit circle and `N ≥ 0`,

`log (1 - z) + Σ_{n=1}^{N} zⁿ / n = - z^{N+1} ∫₀¹ r^N / (1 - r z) dr`,

so the real part `log ‖1 - z‖ + Σ_{n ≤ N} Re(zⁿ) / n` is bounded in modulus by
`∫₀¹ r^N / ‖1 - r z‖ dr`. This file also records the chord identity
`‖1 - r z‖² = (1 - r)² + r ‖1 - z‖²`.
-/

open MeasureTheory Filter Topology

namespace Ising3D

/-- On the unit circle, `‖1 - r z‖² = (1 - r)² + r ‖1 - z‖²`. -/
theorem boundarySeries_norm_sq_one_sub_mul {z : ℂ} (hz : ‖z‖ = 1) (r : ℝ) :
    ‖1 - (r : ℂ) * z‖ ^ 2 = (1 - r) ^ 2 + r * ‖1 - z‖ ^ 2 := by
  have hn : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  linear_combination (r ^ 2 - r) * hn

/-- A point of the unit circle other than `1` has real part `< 1`. -/
theorem boundarySeries_re_lt_one {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) : z.re < 1 := by
  have hn : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  by_contra h
  have h1 : 1 ≤ z.re := not_lt.mp h
  have hre : z.re = 1 := by nlinarith [mul_self_nonneg z.im]
  have him : z.im = 0 := by
    have : z.im * z.im = 0 := by rw [hre] at hn; linarith
    exact mul_self_eq_zero.mp this
  exact hz1 (Complex.ext (by simpa using hre) (by simpa using him))

/-- For `z ≠ 1` on the unit circle and `0 ≤ r ≤ 1`, the number `1 - r z` has positive real
part. -/
theorem boundarySeries_re_one_sub_mul_pos {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 < (1 - (r : ℂ) * z).re := by
  have h := boundarySeries_re_lt_one hz hz1
  simp only [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul]
  rcases le_or_gt z.re 0 with h0 | h0
  · nlinarith
  · nlinarith

/-- For `z ≠ 1` on the unit circle and `0 ≤ r ≤ 1`, `1 - r z ≠ 0`. -/
theorem boundarySeries_one_sub_mul_ne_zero {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 1 - (r : ℂ) * z ≠ 0 := fun h ↦ by
  have := boundarySeries_re_one_sub_mul_pos hz hz1 hr0 hr1
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

/-- The radial derivative of `log (1 - r z) + Σ_{n=1}^{N} (r z)ⁿ / n` is
`- z^{N+1} r^N / (1 - r z)` (geometric series). -/
theorem boundarySeries_hasDerivAt_log_add_sum {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (N : ℕ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    HasDerivAt (fun t : ℝ ↦ Complex.log (1 - (t : ℂ) * z) +
        ∑ n ∈ Finset.range N, ((t : ℂ) * z) ^ (n + 1) / ((n : ℂ) + 1))
      (-(z ^ (N + 1) * (r : ℂ) ^ N / (1 - (r : ℂ) * z))) r := by
  have hne := boundarySeries_one_sub_mul_ne_zero hz hz1 hr0 hr1
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * z) z r := by
    simpa using (hasDerivAt_id r).ofReal_comp.mul_const z
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - (t : ℂ) * z) (-z) r := h1.const_sub 1
  have h3 := h2.clog_real (Complex.mem_slitPlane_iff.2
    (Or.inl (boundarySeries_re_one_sub_mul_pos hz hz1 hr0 hr1)))
  have h4 : ∀ n : ℕ, HasDerivAt (fun t : ℝ ↦ ((t : ℂ) * z) ^ (n + 1) / ((n : ℂ) + 1))
      (z * ((r : ℂ) * z) ^ n) r := by
    intro n
    have hn0 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have := (h1.pow (n + 1)).div_const ((n : ℂ) + 1)
    convert this using 1
    field_simp
    push_cast
    ring
  have h5 := h3.add (HasDerivAt.fun_sum fun n (_ : n ∈ Finset.range N) ↦ h4 n)
  convert h5 using 1
  have hS : (1 - (r : ℂ) * z) * ∑ n ∈ Finset.range N, ((r : ℂ) * z) ^ n =
      1 - ((r : ℂ) * z) ^ N := mul_neg_geom_sum _ _
  rw [← Finset.mul_sum]
  field_simp
  linear_combination (-z) * hS

/-- **Integral form of the Taylor remainder.** For `z ≠ 1` on the unit circle,
`log (1 - z) + Σ_{n=1}^{N} zⁿ / n = ∫₀¹ - z^{N+1} r^N / (1 - r z) dr`. -/
theorem boundarySeries_log_add_sum_eq_integral {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (N : ℕ) :
    Complex.log (1 - z) + ∑ n ∈ Finset.range N, z ^ (n + 1) / ((n : ℂ) + 1) =
      ∫ r in (0 : ℝ)..1, -(z ^ (N + 1) * (r : ℂ) ^ N / (1 - (r : ℂ) * z)) := by
  have hcont : ContinuousOn
      (fun r : ℝ ↦ -(z ^ (N + 1) * (r : ℂ) ^ N / (1 - (r : ℂ) * z))) (Set.uIcc 0 1) := by
    have h1 : Continuous fun r : ℝ ↦ z ^ (N + 1) * (r : ℂ) ^ N := by fun_prop
    have h2 : Continuous fun r : ℝ ↦ 1 - (r : ℂ) * z := by fun_prop
    refine (h1.continuousOn.div h2.continuousOn fun r hr ↦ ?_).neg
    rw [Set.uIcc_of_le zero_le_one] at hr
    exact boundarySeries_one_sub_mul_ne_zero hz hz1 hr.1 hr.2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun r hr ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hr
      exact boundarySeries_hasDerivAt_log_add_sum hz hz1 N hr.1 hr.2)
    hcont.intervalIntegrable
  rw [h]
  simp

/-- **Remainder bound.** For `z ≠ 1` on the unit circle,
`|log ‖1 - z‖ + Σ_{n=1}^{N} Re(zⁿ) / n| ≤ ∫₀¹ r^N / ‖1 - r z‖ dr`. -/
theorem boundarySeries_abs_log_add_sum_le {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (N : ℕ) :
    |Real.log ‖1 - z‖ + ∑ n ∈ Finset.range N, (z ^ (n + 1)).re / ((n : ℝ) + 1)| ≤
      ∫ r in (0 : ℝ)..1, r ^ N / ‖1 - (r : ℂ) * z‖ := by
  have hre : Real.log ‖1 - z‖ + ∑ n ∈ Finset.range N, (z ^ (n + 1)).re / ((n : ℝ) + 1) =
      (Complex.log (1 - z) + ∑ n ∈ Finset.range N, z ^ (n + 1) / ((n : ℂ) + 1)).re := by
    rw [Complex.add_re, Complex.log_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
  rw [hre, boundarySeries_log_add_sum_eq_integral hz hz1 N]
  refine (Complex.abs_re_le_norm _).trans
    ((intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_))
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hr
  simp only [norm_neg, norm_div, norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr.1]

end Ising3D
