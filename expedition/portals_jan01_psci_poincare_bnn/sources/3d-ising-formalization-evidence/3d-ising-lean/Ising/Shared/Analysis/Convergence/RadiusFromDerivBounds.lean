import Ising.Shared.Foundations.Prelude

/-!
# Uniform bounds on derivatives on a circle enlarge the radius of convergence
-/

open scoped ENNReal

namespace Ising3D

/-- The `m`-th derivative at `0` of the sum of `Σ c_m z^m` (positive radius) is `m! · c_m`. -/
theorem iteratedDeriv_ofScalars_sum_zero (c : ℕ → ℂ)
    (hR : 0 < (FormalMultilinearSeries.ofScalars ℂ c).radius) (m : ℕ) :
    iteratedDeriv m (FormalMultilinearSeries.ofScalars ℂ c).sum 0 = m.factorial * c m := by
  have hf :=
    ((FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall hR).hasFPowerSeriesAt
  have h := congrArg (fun p ↦ p.coeff m)
    (hf.eq_formalMultilinearSeries hf.analyticAt.hasFPowerSeriesAt)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h
  have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  rw [h]
  field_simp

/-- Cauchy's estimate for `f^{(n)}` on the circle `|z| = ρ`, where `f = Σ c_m z^m`: if
`|f^{(n)}| / n! ≤ C₀ · B^n` there, then `|c_{k+n}| · C(k+n, n) · ρ^k · (1/B)^n ≤ C₀`. -/
theorem norm_coeff_mul_choose_le_of_iteratedDeriv_bound (c : ℕ → ℂ) (ρ B C₀ : ℝ) (hρ : 0 < ρ)
    (hB : 0 < B) (hρR : ENNReal.ofReal ρ < (FormalMultilinearSeries.ofScalars ℂ c).radius)
    (hbound : ∀ z : ℂ, ‖z‖ = ρ → ∀ n : ℕ,
      ‖iteratedDeriv n (FormalMultilinearSeries.ofScalars ℂ c).sum z‖ / (n.factorial : ℝ) ≤
        C₀ * B ^ n) (k n : ℕ) :
    ‖c (k + n)‖ * ((k + n).choose n : ℝ) * ρ ^ k * (1 / B) ^ n ≤ C₀ := by
  set p := FormalMultilinearSeries.ofScalars ℂ c with hp
  have hR : 0 < p.radius := lt_of_le_of_lt zero_le hρR
  have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.eball 0 p.radius := by
    intro z hz
    rw [Metric.mem_eball, edist_dist]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.1 hz)) hρR
  have hdiff : DiffContOnCl ℂ (iteratedDeriv n p.sum) (Metric.ball 0 ρ) := by
    rw [iteratedDeriv_eq_iterate]
    exact (p.analyticOnNhd.iterated_deriv n).differentiableOn.diffContOnCl_ball hsub
  have hC : ∀ z ∈ Metric.sphere (0 : ℂ) ρ,
      ‖iteratedDeriv n p.sum z‖ ≤ C₀ * B ^ n * n.factorial := by
    intro z hz
    have := hbound z (by simpa using hz) n
    rwa [div_le_iff₀ (by positivity)] at this
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hρ hdiff hC
  have heq : iteratedDeriv k (iteratedDeriv n p.sum) 0 = iteratedDeriv (k + n) p.sum 0 := by
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  rw [heq, hp, iteratedDeriv_ofScalars_sum_zero c hR, norm_mul, Complex.norm_natCast,
    le_div_iff₀ (pow_pos hρ k)] at hcauchy
  have hfac : ((k + n).choose n : ℝ) * k.factorial * n.factorial = (k + n).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k n
  have hpos : (0 : ℝ) < k.factorial * n.factorial * B ^ n := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  calc ‖c (k + n)‖ * ((k + n).choose n : ℝ) * ρ ^ k * (1 / B) ^ n *
        (k.factorial * n.factorial * B ^ n)
      = (k + n).factorial * ‖c (k + n)‖ * ρ ^ k := by
        have hBn : (B ^ n)⁻¹ * B ^ n = 1 := inv_mul_cancel₀ (pow_ne_zero n hB.ne')
        rw [← hfac, one_div, inv_pow]
        linear_combination
          (‖c (k + n)‖ * ((k + n).choose n : ℝ) * ρ ^ k * k.factorial * n.factorial) * hBn
    _ ≤ k.factorial * (C₀ * B ^ n * n.factorial) := hcauchy
    _ = C₀ * (k.factorial * n.factorial * B ^ n) := by ring

/-- Let `f = Σ c_m z^m` have radius of convergence larger than `ρ`. If on the circle `|z| = ρ`
all derivatives satisfy `|f^{(n)}(z)| / n! ≤ C₀ · B^n`, then the radius of convergence is at least
`ρ + 1/B` (Cauchy's estimates for each `f^{(n)}`, then the binomial theorem). -/
theorem le_radius_of_iteratedDeriv_bound (c : ℕ → ℂ) (ρ B C₀ : ℝ) (hρ : 0 < ρ) (hB : 0 < B)
    (hρR : ENNReal.ofReal ρ < (FormalMultilinearSeries.ofScalars ℂ c).radius)
    (hbound : ∀ z : ℂ, ‖z‖ = ρ → ∀ n : ℕ,
      ‖iteratedDeriv n (FormalMultilinearSeries.ofScalars ℂ c).sum z‖ / (n.factorial : ℝ) ≤
        C₀ * B ^ n) :
    ENNReal.ofReal (ρ + 1 / B) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
  have hcoef : ∀ m : ℕ, ‖c m‖ * (ρ + 1 / B) ^ m ≤ (m + 1) * C₀ := by
    intro m
    rw [add_comm ρ, add_pow, Finset.mul_sum]
    calc ∑ n ∈ Finset.range (m + 1), ‖c m‖ * ((1 / B) ^ n * ρ ^ (m - n) * (m.choose n : ℝ))
        ≤ ∑ _n ∈ Finset.range (m + 1), C₀ := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnm : n ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
          have h := norm_coeff_mul_choose_le_of_iteratedDeriv_bound c ρ B C₀ hρ hB hρR hbound
            (m - n) n
          rw [Nat.sub_add_cancel hnm] at h
          calc ‖c m‖ * ((1 / B) ^ n * ρ ^ (m - n) * (m.choose n : ℝ))
              = ‖c m‖ * (m.choose n : ℝ) * ρ ^ (m - n) * (1 / B) ^ n := by ring
            _ ≤ C₀ := h
      _ = (m + 1) * C₀ := by simp
  have hs : 0 < ρ + 1 / B := by positivity
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hr' : (r : ℝ) < ρ + 1 / B := by
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hs] at hr
  set θ : ℝ := r / (ρ + 1 / B) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one hs).2 hr'
  have hsum : Summable fun m : ℕ ↦ C₀ * ((m : ℝ) ^ 1 * θ ^ m + θ ^ m) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_of_nonneg hθ0])).add (summable_geometric_of_lt_one hθ0 hθ1)).mul_left C₀
  refine (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_summable_norm
    (Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hsum)
  have hrθ : (r : ℝ) = (ρ + 1 / B) * θ := by
    rw [hθ]
    field_simp
  calc ‖FormalMultilinearSeries.ofScalars ℂ c m‖ * (r : ℝ) ^ m
      = (‖c m‖ * (ρ + 1 / B) ^ m) * θ ^ m := by
        rw [FormalMultilinearSeries.ofScalars_norm, hrθ, mul_pow]
        ring
    _ ≤ ((m + 1) * C₀) * θ ^ m := mul_le_mul_of_nonneg_right (hcoef m) (pow_nonneg hθ0 m)
    _ = C₀ * ((m : ℝ) ^ 1 * θ ^ m + θ ^ m) := by ring

end Ising3D
