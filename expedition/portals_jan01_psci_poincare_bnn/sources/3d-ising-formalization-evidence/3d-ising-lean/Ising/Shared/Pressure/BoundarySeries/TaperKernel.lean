import Ising.Shared.Pressure.BoundarySeries.Domination

/-!
# Boundary series: the kernel of the centered linear taper

For `m = N + 1` and a point `z ≠ 1` of the unit circle the centered taper kernel is

`K_m(z) = log ‖1 - z‖ + Σ_{n=1}^{m-1} (1 - n/m) Re(zⁿ) / n - 1/(2m)`.

It is the real part of
`z^m / (m (1 - z)) + log (1 - z) + Σ_{n=1}^{m-1} zⁿ / n
  = (z^{m+1} / (1 - z)) ∫₀¹ r^{m-1} (1 - r) / (1 - r z) dr`
(the center `1/(2m)` comes from `Re (z / (1 - z)) = -1/2`). Two pointwise bounds follow, with
`s = ‖1 - z‖`:

* (far) `|K_m(z)| ≤ 1 / ((m² - 1/4) s²)` for every `z ≠ 1`;
* (near) `|K_m(z)| ≤ log (1 / (m s)) + 2` when `s ≤ 1/m` and `m ≥ 2`.
-/

open MeasureTheory Filter Topology

namespace Ising3D

/-- The centered taper kernel `K_m(z) = log ‖1 - z‖ + Σ_{n=1}^{m-1} (1 - n/m) Re(zⁿ)/n - 1/(2m)`
with `m = N + 1` (the sum is indexed by `n + 1`, `n < N`). -/
noncomputable def boundarySeriesTaperKernel (N : ℕ) (z : ℂ) : ℝ :=
  Real.log ‖1 - z‖ + ∑ n ∈ Finset.range N,
    (1 - ((n : ℝ) + 1) / ((N : ℝ) + 1)) * ((z ^ (n + 1)).re / ((n : ℝ) + 1)) -
      1 / (2 * ((N : ℝ) + 1))

/-- On the unit circle, `Re (z / (1 - z)) = -1/2` for `z ≠ 1`. -/
theorem boundarySeries_re_div_one_sub {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    (z / (1 - z)).re = -(1 / 2) := by
  have hn : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  have hre := boundarySeries_re_lt_one hz hz1
  have hN : Complex.normSq (1 - z) = 2 * (1 - z.re) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    linear_combination hn
  rw [Complex.div_re, hN, ← add_div, div_eq_iff (by linarith : 2 * (1 - z.re) ≠ 0)]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  linear_combination (-1 : ℝ) * hn

/-- The integrand `z^{m+1} r^{m-1} (1 - r) / ((1 - z)(1 - r z))` is continuous on `[0, 1]`. -/
theorem boundarySeries_taper_integrand_continuousOn {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1)
    (N : ℕ) :
    ContinuousOn (fun r : ℝ ↦ z ^ (N + 2) * ((r : ℂ) ^ N * (1 - (r : ℂ))) /
      ((1 - z) * (1 - (r : ℂ) * z))) (Set.uIcc 0 1) := by
  have h1 : Continuous fun r : ℝ ↦ z ^ (N + 2) * ((r : ℂ) ^ N * (1 - (r : ℂ))) := by fun_prop
  have h2 : Continuous fun r : ℝ ↦ (1 - z) * (1 - (r : ℂ) * z) := by fun_prop
  refine h1.continuousOn.div h2.continuousOn fun r hr ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hr
  exact mul_ne_zero (sub_ne_zero.2 hz1.symm)
    (boundarySeries_one_sub_mul_ne_zero hz hz1 hr.1 hr.2)

/-- **Integral form of the tapered remainder.** For `z ≠ 1` on the unit circle and `m = N + 1`,
`z^m / (m (1 - z)) + log (1 - z) + Σ_{n=1}^{m-1} zⁿ / n
  = ∫₀¹ z^{m+1} r^{m-1} (1 - r) / ((1 - z)(1 - r z)) dr`. -/
theorem boundarySeries_taper_eq_integral {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (N : ℕ) :
    z ^ (N + 1) / (((N : ℂ) + 1) * (1 - z)) + (Complex.log (1 - z) +
        ∑ n ∈ Finset.range N, z ^ (n + 1) / ((n : ℂ) + 1)) =
      ∫ r in (0 : ℝ)..1, z ^ (N + 2) * ((r : ℂ) ^ N * (1 - (r : ℂ))) /
        ((1 - z) * (1 - (r : ℂ) * z)) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.2 hz1.symm
  have hN0 : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
  have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ z ^ (N + 1) * (t : ℂ) ^ (N + 1) / (((N : ℂ) + 1) * (1 - z)) +
        (Complex.log (1 - (t : ℂ) * z) +
          ∑ n ∈ Finset.range N, ((t : ℂ) * z) ^ (n + 1) / ((n : ℂ) + 1)))
      (z ^ (N + 2) * ((r : ℂ) ^ N * (1 - (r : ℂ))) / ((1 - z) * (1 - (r : ℂ) * z))) r := by
    intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    have hne := boundarySeries_one_sub_mul_ne_zero hz hz1 hr.1 hr.2
    have hp : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (N + 1)) (((N : ℂ) + 1) * (r : ℂ) ^ N) r := by
      have := (hasDerivAt_id r).ofReal_comp.fun_pow (N + 1)
      simpa using this
    have h1 := ((hp.const_mul (z ^ (N + 1))).div_const (((N : ℂ) + 1) * (1 - z))).fun_add
      (boundarySeries_hasDerivAt_log_add_sum hz hz1 N hr.1 hr.2)
    convert h1 using 1
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (boundarySeries_taper_integrand_continuousOn hz hz1 N).intervalIntegrable
  rw [h]
  simp

/-- The taper kernel is the real part of the tapered complex remainder:
`K_m(z) = Re (z^m / (m (1 - z)) + log (1 - z) + Σ_{n=1}^{m-1} zⁿ / n)`. -/
theorem boundarySeries_taperKernel_eq_re {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (N : ℕ) :
    boundarySeriesTaperKernel N z =
      (z ^ (N + 1) / (((N : ℂ) + 1) * (1 - z)) + (Complex.log (1 - z) +
        ∑ n ∈ Finset.range N, z ^ (n + 1) / ((n : ℂ) + 1))).re := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.2 hz1.symm
  have hm : (N : ℝ) + 1 ≠ 0 := by positivity
  have hS : (1 - z) * ∑ n ∈ Finset.range N, z ^ n = 1 - z ^ N := mul_neg_geom_sum z N
  have hshift : ∑ n ∈ Finset.range N, z ^ (n + 1) = z * ∑ n ∈ Finset.range N, z ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ pow_succ' z n
  have hgeo : z ^ (N + 1) / (1 - z) = z / (1 - z) - ∑ n ∈ Finset.range N, z ^ (n + 1) := by
    rw [hshift]
    field_simp
    linear_combination z * hS
  have hfirst : (z ^ (N + 1) / (((N : ℂ) + 1) * (1 - z))).re =
      (-(1 / 2) - ∑ n ∈ Finset.range N, (z ^ (n + 1)).re) / ((N : ℝ) + 1) := by
    have hrw : z ^ (N + 1) / (((N : ℂ) + 1) * (1 - z)) =
        z ^ (N + 1) / (1 - z) / (((N : ℝ) + 1 : ℝ) : ℂ) := by
      push_cast
      field_simp
    rw [hrw, Complex.div_ofReal_re, hgeo, Complex.sub_re, boundarySeries_re_div_one_sub hz hz1,
      Complex.re_sum]
  have hsecond : (∑ n ∈ Finset.range N, z ^ (n + 1) / ((n : ℂ) + 1)).re =
      ∑ n ∈ Finset.range N, (z ^ (n + 1)).re / ((n : ℝ) + 1) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
  have hsum : ∑ n ∈ Finset.range N,
      (1 - ((n : ℝ) + 1) / ((N : ℝ) + 1)) * ((z ^ (n + 1)).re / ((n : ℝ) + 1)) =
      ∑ n ∈ Finset.range N, (z ^ (n + 1)).re / ((n : ℝ) + 1) -
        (∑ n ∈ Finset.range N, (z ^ (n + 1)).re) / ((N : ℝ) + 1) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [boundarySeriesTaperKernel, Complex.add_re, Complex.add_re, hfirst, hsecond,
    Complex.log_re, hsum]
  field_simp
  ring

/-- **Far bound.** For `z ≠ 1` on the unit circle and `m = N + 1`,
`|K_m(z)| ≤ 1 / ((m² - 1/4) ‖1 - z‖²)`. -/
theorem boundarySeries_abs_taperKernel_le_far {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (N : ℕ) :
    |boundarySeriesTaperKernel N z| ≤ 1 / ((((N : ℝ) + 1) ^ 2 - 1 / 4) * ‖1 - z‖ ^ 2) := by
  have hs : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hz1.symm)
  set s : ℝ := ‖1 - z‖ with hsdef
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [boundarySeries_taperKernel_eq_re hz hz1, boundarySeries_taper_eq_integral hz hz1]
  refine (Complex.abs_re_le_norm _).trans
    ((intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_)
  have hI1 := (boundarySeries_taper_integrand_continuousOn hz hz1 N).norm.intervalIntegrable
    (μ := volume)
  have hI2 : IntervalIntegrable (fun r : ℝ ↦
      1 / s ^ 2 * (r ^ ((N : ℝ) - 1 / 2) - r ^ ((N : ℝ) + 1 / 2))) volume 0 1 :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).sub
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
  have hbound : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ‖z ^ (N + 2) * ((r : ℂ) ^ N * (1 - (r : ℂ))) / ((1 - z) * (1 - (r : ℂ) * z))‖ ≤
        1 / s ^ 2 * (r ^ ((N : ℝ) - 1 / 2) - r ^ ((N : ℝ) + 1 / 2)) := by
    intro r hr
    have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr.1
    have hsr2 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.1.le
    have hnorm : ‖z ^ (N + 2) * ((r : ℂ) ^ N * (1 - (r : ℂ))) /
        ((1 - z) * (1 - (r : ℂ) * z))‖ = r ^ N * (1 - r) / (s * ‖1 - (r : ℂ) * z‖) := by
      rw [show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; ring]
      simp only [norm_div, norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hr.1.le, abs_of_nonneg (sub_nonneg.2 hr.2.le)]
      rw [← hsdef]
    have hlow : Real.sqrt r * s ≤ ‖1 - (r : ℂ) * z‖ := by
      have h1 : r * s ^ 2 ≤ ‖1 - (r : ℂ) * z‖ ^ 2 := by
        rw [boundarySeries_norm_sq_one_sub_mul hz]
        nlinarith [sq_nonneg (1 - r)]
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_mul hr.1.le, Real.sqrt_sq hs.le, Real.sqrt_sq (norm_nonneg _)] at h2
    have e1 : r ^ ((N : ℝ) - 1 / 2) = r ^ N / Real.sqrt r := by
      rw [Real.rpow_sub hr.1, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    have e2 : r ^ ((N : ℝ) + 1 / 2) = r ^ N * Real.sqrt r := by
      rw [Real.rpow_add hr.1, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    rw [hnorm, e1, e2]
    calc r ^ N * (1 - r) / (s * ‖1 - (r : ℂ) * z‖)
        ≤ r ^ N * (1 - r) / (s * (Real.sqrt r * s)) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (pow_nonneg hr.1.le _) (sub_nonneg.2 hr.2.le)) (by positivity)
            (mul_le_mul_of_nonneg_left hlow hs.le)
      _ = 1 / s ^ 2 * (r ^ N / Real.sqrt r - r ^ N * Real.sqrt r) := by
          have h1r : 1 - r = 1 - Real.sqrt r * Real.sqrt r := by rw [hsr2]
          rw [h1r]
          field_simp
  refine (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hI1 hI2 hbound).trans
    (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)),
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
    Real.one_rpow, Real.one_rpow, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
  have ha : (N : ℝ) - 1 / 2 + 1 = (N : ℝ) + 1 / 2 := by ring
  have hb : (N : ℝ) + 1 / 2 + 1 = (N : ℝ) + 3 / 2 := by ring
  have hc : ((N : ℝ) + 1) ^ 2 - 1 / 4 = ((N : ℝ) + 1 / 2) * ((N : ℝ) + 3 / 2) := by ring
  have h1 : (N : ℝ) + 1 / 2 ≠ 0 := by positivity
  have h2 : (N : ℝ) + 3 / 2 ≠ 0 := by positivity
  rw [ha, hb, hc, sub_zero]
  field_simp
  ring

/-- For `z` on the unit circle, `‖1 - zᵏ‖ ≤ k ‖1 - z‖`. -/
theorem boundarySeries_norm_one_sub_pow_le {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    ‖1 - z ^ k‖ ≤ k * ‖1 - z‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 1 - z ^ (k + 1) = (1 - z ^ k) + z ^ k * (1 - z) := by ring
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, hz, one_pow, one_mul]
    push_cast
    linarith

/-- **Near bound.** For `z ≠ 1` on the unit circle, `m = N + 1 ≥ 2` and `‖1 - z‖ ≤ 1/m`,
`|K_m(z)| ≤ log (1 / (m ‖1 - z‖)) + 2` (in fact `K_m(z) ≤ 0` there). -/
theorem boundarySeries_abs_taperKernel_le_near {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (N : ℕ)
    (hN : 1 ≤ N) (hs : ‖1 - z‖ ≤ 1 / ((N : ℝ) + 1)) :
    |boundarySeriesTaperKernel N z| ≤ Real.log (1 / (((N : ℝ) + 1) * ‖1 - z‖)) + 2 := by
  have hs0 : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hz1.symm)
  set s : ℝ := ‖1 - z‖ with hsdef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set m : ℝ := (N : ℝ) + 1 with hmdef
  have hm0 : 0 < m := by positivity
  have hms : m * s ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hs hm0.le
    rwa [mul_one_div, div_self hm0.ne'] at this
  -- real parts of the powers
  have ha1 : ∀ n : ℕ, (z ^ (n + 1)).re ≤ 1 := fun n ↦ by
    have := Complex.re_le_norm (z ^ (n + 1))
    rwa [norm_pow, hz, one_pow] at this
  have ha2 : ∀ n : ℕ, 1 - (z ^ (n + 1)).re ≤ ((n : ℝ) + 1) ^ 2 * s ^ 2 / 2 := by
    intro n
    have hk := boundarySeries_norm_one_sub_pow_le hz (n + 1)
    have hw : ‖z ^ (n + 1)‖ = 1 := by rw [norm_pow, hz, one_pow]
    have hsq := boundarySeries_norm_sq_one_sub_mul hw 1
    simp only [Complex.ofReal_one, one_mul, sub_self] at hsq
    have hw2 : ‖1 - z ^ (n + 1)‖ ^ 2 = 2 * (1 - (z ^ (n + 1)).re) := by
      have hn : (z ^ (n + 1)).re * (z ^ (n + 1)).re + (z ^ (n + 1)).im * (z ^ (n + 1)).im = 1 := by
        rw [← Complex.normSq_apply, ← Complex.sq_norm, hw, one_pow]
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
      linear_combination hn
    have hk2 : ‖1 - z ^ (n + 1)‖ ^ 2 ≤ (((n + 1 : ℕ) : ℝ) * s) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hk 2
    push_cast at hk2
    nlinarith
  -- the decomposition `K = log s + (H - N/m) - C - 1/(2m)`
  set H : ℝ := ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) with hHdef
  set C : ℝ := ∑ n ∈ Finset.range N,
    (1 - ((n : ℝ) + 1) / m) * ((1 - (z ^ (n + 1)).re) / ((n : ℝ) + 1)) with hCdef
  have hdecomp : boundarySeriesTaperKernel N z =
      Real.log s + (H - N / m) - C - 1 / (2 * m) := by
    have h1 : ∑ n ∈ Finset.range N,
        (1 - ((n : ℝ) + 1) / m) * ((z ^ (n + 1)).re / ((n : ℝ) + 1)) = (H - N / m) - C := by
      have h2 : (N : ℝ) / m = ∑ _n ∈ Finset.range N, 1 / m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
      rw [h2, hHdef, hCdef, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [boundarySeriesTaperKernel, h1, ← hsdef, ← hmdef]
    ring
  have hterm : ∀ n ∈ Finset.range N,
      0 ≤ (1 - ((n : ℝ) + 1) / m) * ((1 - (z ^ (n + 1)).re) / ((n : ℝ) + 1)) ∧
        (1 - ((n : ℝ) + 1) / m) * ((1 - (z ^ (n + 1)).re) / ((n : ℝ) + 1)) ≤ 1 / (2 * m) := by
    intro n hn
    have hn' : ((n : ℝ) + 1) ≤ N := by exact_mod_cast Finset.mem_range.mp hn
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hw0 : 0 ≤ 1 - ((n : ℝ) + 1) / m := by
      rw [sub_nonneg, div_le_one hm0]
      linarith
    have hw1 : 1 - ((n : ℝ) + 1) / m ≤ 1 := by
      have : 0 ≤ ((n : ℝ) + 1) / m := by positivity
      linarith
    have hq0 : 0 ≤ (1 - (z ^ (n + 1)).re) / ((n : ℝ) + 1) :=
      div_nonneg (sub_nonneg.2 (ha1 n)) hn0.le
    have hq1 : (1 - (z ^ (n + 1)).re) / ((n : ℝ) + 1) ≤ 1 / (2 * m) := by
      rw [div_le_div_iff₀ hn0 (by positivity)]
      have h3 := ha2 n
      have h4 : m * s ^ 2 * m ≤ 1 := by nlinarith [mul_nonneg hm0.le hs0.le]
      have h5 : ((n : ℝ) + 1) * s ^ 2 * m ≤ 1 := by
        nlinarith [mul_nonneg (sq_nonneg s) hm0.le]
      nlinarith [mul_nonneg hn0.le hn0.le]
    exact ⟨mul_nonneg hw0 hq0, by nlinarith⟩
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun n hn ↦ (hterm n hn).1
  have hC1 : C ≤ 1 / 2 := by
    have h1 : C ≤ ∑ _n ∈ Finset.range N, 1 / (2 * m) :=
      Finset.sum_le_sum fun n hn ↦ (hterm n hn).2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- harmonic numbers against the logarithm
  have hHh : (harmonic N : ℝ) = H := by
    simp [harmonic, hHdef]
  have hH1 : Real.log m ≤ H := by
    have := log_add_one_le_harmonic N
    rw [hHh] at this
    simpa [hmdef] using this
  have hH2 : H ≤ 1 + Real.log m - 1 / m := by
    have h1 := harmonic_le_one_add_log N
    rw [hHh] at h1
    have hNpos : (0 : ℝ) < N := by linarith
    have h2 : Real.log ((N : ℝ) / m) ≤ (N : ℝ) / m - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hNpos.ne' hm0.ne'] at h2
    have h3 : (N : ℝ) / m - 1 = -(1 / m) := by
      rw [hmdef]
      field_simp
      ring
    linarith
  have hNm : (N : ℝ) / m = 1 - 1 / m := by
    rw [hmdef]
    field_simp
    ring
  have hlog : Real.log (1 / (m * s)) = -(Real.log m + Real.log s) := by
    rw [one_div, Real.log_inv, Real.log_mul hm0.ne' hs0.ne']
  have hlogms : Real.log m + Real.log s ≤ 0 := by
    rw [← Real.log_mul hm0.ne' hs0.ne']
    exact Real.log_nonpos (by positivity) hms
  have hm1 : 0 < 1 / m := by positivity
  have hm2 : 1 / (2 * m) = 1 / m / 2 := by
    field_simp
  rw [hdecomp, hlog, hNm, hm2, abs_le]
  constructor <;> linarith

end Ising3D
