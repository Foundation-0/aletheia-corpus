import Ising.Shared.Pressure.BoundarySeries.Domination

/-!
# Boundary series: the uniform remainder bound for points on the circle

For `v` points `c_i ≠ 1` of the unit circle obeying the chord-counting estimate
`#{i : ‖1 - c_i‖ ≤ t} ≤ v t`, and every `N ≥ 1`,

`|Σ_i (log ‖1 - c_i‖ + Σ_{n=1}^{N} Re(c_iⁿ) / n)| ≤ v (H_N + log 2) / N`,

where `H_N = 1 + 1/2 + ⋯ + 1/N`. The right side is `v ∫₀¹ r^{N-1} log (2 / (1 - r)) dr`.
-/

open MeasureTheory Filter Topology

namespace Ising3D

/-- `∫₀¹ r^M log (2 / (1 - r)) dr = (H_{M+1} + log 2) / (M + 1)`, and the integrand is
integrable. -/
theorem boundarySeries_integral_pow_mul_log (M : ℕ) :
    IntervalIntegrable (fun r : ℝ ↦ r ^ M * Real.log (2 / (1 - r))) volume 0 1 ∧
      ∫ r in (0 : ℝ)..1, r ^ M * Real.log (2 / (1 - r)) =
        ((∑ n ∈ Finset.range (M + 1), 1 / ((n : ℝ) + 1)) + Real.log 2) / (M + 1) := by
  set Φ : ℝ → ℝ := fun r ↦ (r ^ (M + 1) * Real.log 2 + (1 - r ^ (M + 1)) * Real.log (1 - r) +
    ∑ k ∈ Finset.range (M + 1), r ^ (k + 1) / ((k : ℝ) + 1)) / ((M : ℝ) + 1) with hΦ
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hcont : Continuous Φ := by
    have h1 : (fun r : ℝ ↦ (1 - r ^ (M + 1)) * Real.log (1 - r)) =
        fun r ↦ (∑ k ∈ Finset.range (M + 1), r ^ k) * ((1 - r) * Real.log (1 - r)) := by
      funext r
      rw [← mul_assoc, geom_sum_mul_neg]
    have h2 : Continuous fun r : ℝ ↦ (1 - r) * Real.log (1 - r) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    have h3 : Continuous fun r : ℝ ↦ (1 - r ^ (M + 1)) * Real.log (1 - r) := by
      rw [h1]
      exact (by fun_prop : Continuous fun r : ℝ ↦ ∑ k ∈ Finset.range (M + 1), r ^ k).mul h2
    have h4 : Continuous fun r : ℝ ↦ r ^ (M + 1) * Real.log 2 := by fun_prop
    have h5 : Continuous fun r : ℝ ↦
        ∑ k ∈ Finset.range (M + 1), r ^ (k + 1) / ((k : ℝ) + 1) := by fun_prop
    exact ((h4.add h3).add h5).div_const _
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Φ (r ^ M * Real.log (2 / (1 - r))) r := by
    intro r hr
    have h1r : 0 < 1 - r := sub_pos.2 hr.2
    have hp : HasDerivAt (fun r : ℝ ↦ r ^ (M + 1)) (((M : ℝ) + 1) * r ^ M) r := by
      simpa using hasDerivAt_pow (M + 1) r
    have ha := hp.mul_const (Real.log 2)
    have hb2 : HasDerivAt (fun r : ℝ ↦ Real.log (1 - r)) (-1 / (1 - r)) r :=
      ((hasDerivAt_id' r).const_sub 1).log h1r.ne'
    have hb := (hp.const_sub 1).fun_mul hb2
    have hc : HasDerivAt (fun r : ℝ ↦ ∑ k ∈ Finset.range (M + 1), r ^ (k + 1) / ((k : ℝ) + 1))
        (∑ k ∈ Finset.range (M + 1), r ^ k) r := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      have hpk : HasDerivAt (fun r : ℝ ↦ r ^ (k + 1)) (((k : ℝ) + 1) * r ^ k) r := by
        simpa using hasDerivAt_pow (k + 1) r
      have := hpk.div_const ((k : ℝ) + 1)
      convert this using 1
      field_simp
    have hall := ((ha.fun_add hb).fun_add hc).div_const ((M : ℝ) + 1)
    convert hall using 1
    have hgeo : (∑ k ∈ Finset.range (M + 1), r ^ k) * (1 - r) = 1 - r ^ (M + 1) :=
      geom_sum_mul_neg r (M + 1)
    rw [Real.log_div two_ne_zero h1r.ne']
    field_simp
    linear_combination (-1 : ℝ) * hgeo
  have hnonneg : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ r ^ M * Real.log (2 / (1 - r)) := by
    intro r hr
    have h1r : 0 < 1 - r := sub_pos.2 hr.2
    refine mul_nonneg (pow_nonneg hr.1.le _) (Real.log_nonneg ?_)
    rw [le_div_iff₀ h1r]
    linarith [hr.1]
  have hI : IntervalIntegrable (fun r : ℝ ↦ r ^ M * Real.log (2 / (1 - r))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := Φ) hcont.continuousOn
      (fun r hr ↦ hderiv r (by simpa using hr)) (fun r hr ↦ hnonneg r (by simpa using hr))
  refine ⟨hI, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont.continuousOn
    hderiv hI]
  simp only [hΦ]
  simp [add_comm]

/-- **Uniform remainder bound on the circle.** If `v` points `c_i ≠ 1` of the unit circle obey
the chord-counting estimate, then for `N = M + 1 ≥ 1`,
`|Σ_i (log ‖1 - c_i‖ + Σ_{n=1}^{N} Re(c_iⁿ) / n)| ≤ v (H_N + log 2) / N`. -/
theorem boundarySeries_abs_sum_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (c : ι → ℂ)
    (hc : ∀ i ∈ s, ‖c i‖ = 1) (hc1 : ∀ i ∈ s, c i ≠ 1)
    (hcount : ∀ t : ℝ, 0 < t → ((s.filter fun i ↦ ‖1 - c i‖ ≤ t).card : ℝ) ≤ s.card * t)
    (M : ℕ) :
    |∑ i ∈ s, (Real.log ‖1 - c i‖ +
        ∑ n ∈ Finset.range (M + 1), ((c i) ^ (n + 1)).re / ((n : ℝ) + 1))| ≤
      s.card * (((∑ n ∈ Finset.range (M + 1), 1 / ((n : ℝ) + 1)) + Real.log 2) / (M + 1)) := by
  obtain ⟨hI, hval⟩ := boundarySeries_integral_pow_mul_log M
  have hint : ∀ i ∈ s, IntervalIntegrable
      (fun r : ℝ ↦ r ^ (M + 1) / ‖1 - (r : ℂ) * c i‖) volume 0 1 := by
    intro i hi
    refine ContinuousOn.intervalIntegrable ?_
    have h1 : Continuous fun r : ℝ ↦ r ^ (M + 1) := by fun_prop
    have h2 : Continuous fun r : ℝ ↦ ‖1 - (r : ℂ) * c i‖ := by fun_prop
    refine h1.continuousOn.div h2.continuousOn fun r hr ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hr
    exact norm_ne_zero_iff.2
      (boundarySeries_one_sub_mul_ne_zero (hc i hi) (hc1 i hi) hr.1 hr.2)
  have hint' : IntervalIntegrable
      (fun r : ℝ ↦ ∑ i ∈ s, r ^ (M + 1) / ‖1 - (r : ℂ) * c i‖) volume 0 1 := by
    have := IntervalIntegrable.sum s hint
    simpa only [Finset.sum_fn] using this
  have hpt : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∑ i ∈ s, r ^ (M + 1) / ‖1 - (r : ℂ) * c i‖ ≤
      s.card * (r ^ M * Real.log (2 / (1 - r))) := by
    intro r hr
    have h1r : 0 < 1 - r := sub_pos.2 hr.2
    have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr.1
    have hs1 : Real.sqrt r ≤ 1 := Real.sqrt_le_one.2 hr.2.le
    have hL : 0 ≤ Real.log (2 / (1 - r)) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ h1r]
      linarith [hr.1]
    have hk := boundarySeries_sum_inv_norm_le s hs c hc hc1 hcount hr.1 hr.2
    have hrw : ∑ i ∈ s, r ^ (M + 1) / ‖1 - (r : ℂ) * c i‖ =
        r ^ (M + 1) * ∑ i ∈ s, 1 / ‖1 - (r : ℂ) * c i‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_one_div]
    rw [hrw]
    calc r ^ (M + 1) * ∑ i ∈ s, 1 / ‖1 - (r : ℂ) * c i‖
        ≤ r ^ (M + 1) * (s.card * (Real.log (2 / (1 - r)) / Real.sqrt r)) :=
          mul_le_mul_of_nonneg_left hk (pow_nonneg hr.1.le _)
      _ = s.card * (r ^ M * Real.log (2 / (1 - r))) * Real.sqrt r := by
          have hdiv : r / Real.sqrt r = Real.sqrt r := Real.div_sqrt
          rw [pow_succ]
          rw [show r ^ M * r * (s.card * (Real.log (2 / (1 - r)) / Real.sqrt r)) =
            s.card * (r ^ M * Real.log (2 / (1 - r))) * (r / Real.sqrt r) by ring, hdiv]
      _ ≤ s.card * (r ^ M * Real.log (2 / (1 - r))) * 1 :=
          mul_le_mul_of_nonneg_left hs1
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hr.1.le _) hL))
      _ = s.card * (r ^ M * Real.log (2 / (1 - r))) := mul_one _
  calc |∑ i ∈ s, (Real.log ‖1 - c i‖ +
        ∑ n ∈ Finset.range (M + 1), ((c i) ^ (n + 1)).re / ((n : ℝ) + 1))|
      ≤ ∑ i ∈ s, |Real.log ‖1 - c i‖ +
        ∑ n ∈ Finset.range (M + 1), ((c i) ^ (n + 1)).re / ((n : ℝ) + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, ∫ r in (0 : ℝ)..1, r ^ (M + 1) / ‖1 - (r : ℂ) * c i‖ :=
        Finset.sum_le_sum fun i hi ↦
          boundarySeries_abs_log_add_sum_le (hc i hi) (hc1 i hi) (M + 1)
    _ = ∫ r in (0 : ℝ)..1, ∑ i ∈ s, r ^ (M + 1) / ‖1 - (r : ℂ) * c i‖ :=
        (intervalIntegral.integral_finsetSum hint).symm
    _ ≤ ∫ r in (0 : ℝ)..1, s.card * (r ^ M * Real.log (2 / (1 - r))) :=
        intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hint' (hI.const_mul _) hpt
    _ = s.card * (((∑ n ∈ Finset.range (M + 1), 1 / ((n : ℝ) + 1)) + Real.log 2) / (M + 1)) := by
        rw [intervalIntegral.integral_const_mul, hval]

end Ising3D
