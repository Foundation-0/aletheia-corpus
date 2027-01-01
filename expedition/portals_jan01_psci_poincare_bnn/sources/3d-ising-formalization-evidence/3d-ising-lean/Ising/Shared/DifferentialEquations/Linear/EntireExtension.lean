import Ising.Shared.Analysis.PowerSeries.LeibnizComplex
import Ising.Shared.DifferentialEquations.Linear.ODETaylorBoundComplex

/-!
# Solutions of constant-coefficient linear ODEs are entire of exponential type
-/

open scoped Polynomial Topology

namespace Ising3D

/-- Differentiating a constant-coefficient ODE `Σ q_i g^{(i)} = β` (valid near `0`) `n ≥ 1` times
gives the linear recurrence `Σ_{i ≤ deg Q} q_i g^{(n+i)}(0) = 0`. -/
theorem sum_coeff_mul_iteratedDeriv_eq_zero (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (Q : ℂ[X])
    (β : ℂ) (h : ∀ᶠ K : ℂ in 𝓝 0, (Q.sum fun i q ↦ q * iteratedDeriv i g K) = β)
    (n : ℕ) (hn : n ≠ 0) :
    ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * iteratedDeriv (n + i) g 0 = 0 := by
  have hF : (fun K ↦ ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * iteratedDeriv i g K)
      =ᶠ[𝓝 0] fun _ ↦ β := h.mono fun K hK ↦ by
    rw [← hK, Polynomial.sum_over_range _ fun _ ↦ zero_mul _]
  have hcd : ∀ i, ContDiffAt ℂ n (iteratedDeriv i g) 0 := fun i ↦ by
    rw [iteratedDeriv_eq_iterate]
    exact (hg.iterated_deriv i).contDiffAt
  have h0 := hF.iteratedDeriv_eq n
  rw [iteratedDeriv_fun_sum fun i _ ↦ contDiffAt_const.mul (hcd i)] at h0
  simpa [iteratedDeriv_const_mul_field, iteratedDeriv_iteratedDeriv_complex, iteratedDeriv_const,
    hn] using h0

/-- A sequence satisfying a nontrivial constant-coefficient linear recurrence (for all shifts
`n ≥ 1`) grows at most geometrically. -/
theorem exists_geometric_bound_of_recurrence (u : ℕ → ℂ) (Q : ℂ[X]) (hQ : Q ≠ 0)
    (hrec : ∀ n, n ≠ 0 → ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * u (n + i) = 0) :
    ∃ A B : ℝ, 0 ≤ A ∧ 1 ≤ B ∧ ∀ n, ‖u n‖ ≤ A * B ^ n := by
  set s := Q.natDegree
  have hlc : Q.coeff s ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hQ
  have hlc' : 0 < ‖Q.coeff s‖ := norm_pos_iff.2 hlc
  set B : ℝ := 1 + ∑ i ∈ Finset.range s, ‖Q.coeff i‖ / ‖Q.coeff s‖
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ by positivity)
  refine ⟨∑ j ∈ Finset.range (s + 1), ‖u j‖, B, Finset.sum_nonneg fun j _ ↦ norm_nonneg _, hB,
    geometric_bound_of_recurrence_explicit (fun n ↦ ‖u n‖) (s + 1) B hB (fun n ↦ norm_nonneg _)
      fun n S hS hj ↦ ?_⟩
  have h1 := hrec (n + 1) n.succ_ne_zero
  rw [Finset.sum_range_succ] at h1
  have h1' : Q.coeff s * u (n + 1 + s) =
      -∑ i ∈ Finset.range s, Q.coeff i * u (n + 1 + i) := by
    linear_combination h1
  have h2 : ‖Q.coeff s‖ * ‖u (n + (s + 1))‖ ≤ ‖Q.coeff s‖ * ((B - 1) * S) := by
    rw [← norm_mul, show n + (s + 1) = n + 1 + s by omega, h1', norm_neg]
    calc ‖∑ i ∈ Finset.range s, Q.coeff i * u (n + 1 + i)‖
        ≤ ∑ i ∈ Finset.range s, ‖Q.coeff i‖ * S := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hj _ (by simp at hi; omega)) (norm_nonneg _)
      _ = ‖Q.coeff s‖ * ((B - 1) * S) := by
          simp only [B, add_sub_cancel_left, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          field_simp
  have h3 := le_of_mul_le_mul_left h2 hlc'
  show ‖u (n + (s + 1))‖ ≤ B * S
  nlinarith

/-- If `‖c n‖ ≤ A Bⁿ / n!` for all `n`, then the sum of `Σ c n zⁿ` is bounded by
`A exp (B ‖z‖)`. -/
theorem norm_ofScalars_sum_le_of_bound (c : ℕ → ℂ) (A B : ℝ)
    (hc : ∀ n, ‖c n‖ ≤ A * B ^ n / n.factorial) (K : ℂ) :
    ‖(FormalMultilinearSeries.ofScalars ℂ c).sum K‖ ≤ A * Real.exp (B * ‖K‖) := by
  have hle : ∀ n, ‖c n • K ^ n‖ ≤ A * ((B * ‖K‖) ^ n / n.factorial) := fun n ↦ by
    rw [norm_smul, norm_pow, mul_pow]
    calc ‖c n‖ * ‖K‖ ^ n ≤ A * B ^ n / n.factorial * ‖K‖ ^ n :=
          mul_le_mul_of_nonneg_right (hc n) (by positivity)
      _ = A * (B ^ n * ‖K‖ ^ n / n.factorial) := by ring
  have hs : Summable fun n ↦ A * ((B * ‖K‖) ^ n / n.factorial) :=
    (Real.summable_pow_div_factorial _).mul_left A
  have hs' : Summable fun n ↦ ‖c n • K ^ n‖ :=
    Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) hle hs
  change ‖FormalMultilinearSeries.ofScalarsSum c K‖ ≤ _
  rw [FormalMultilinearSeries.ofScalars_sum_eq, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div,
    ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hs').trans (Summable.tsum_le_tsum hle hs' hs)

/-- A germ of analytic function at `0` satisfying a nontrivial linear ODE with constant
coefficients and constant right-hand side extends to an entire function of exponential type,
together with its derivative. -/
theorem exists_entire_extension_of_const_coeff_ode (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0)
    (Q : ℂ[X]) (hQ : Q ≠ 0) (β : ℂ)
    (h : ∀ᶠ K : ℂ in 𝓝 0, (Q.sum fun i q ↦ q * iteratedDeriv i g K) = β) :
    ∃ (F : ℂ → ℂ) (A B : ℝ), Differentiable ℂ F ∧ F =ᶠ[𝓝 0] g ∧ 0 ≤ A ∧ 0 ≤ B ∧
      ∀ K : ℂ, ‖F K‖ ≤ A * Real.exp (B * ‖K‖) ∧ ‖deriv F K‖ ≤ A * Real.exp (B * ‖K‖) := by
  obtain ⟨A₀, B, hA₀, hB, hbound⟩ := exists_geometric_bound_of_recurrence
    (fun n ↦ iteratedDeriv n g 0) Q hQ (sum_coeff_mul_iteratedDeriv_eq_zero g hg Q β h)
  set c : ℕ → ℂ := fun n ↦ iteratedDeriv n g 0 / n.factorial
  set p := FormalMultilinearSeries.ofScalars ℂ c
  have hc : ∀ n, ‖c n‖ ≤ A₀ * B ^ n / n.factorial := fun n ↦ by
    simp only [c, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hbound n) (by positivity)
  have hrad : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r ↦ ?_
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (B * r)).mul_left A₀)
    rw [FormalMultilinearSeries.ofScalars_norm, mul_pow]
    calc ‖c n‖ * (r : ℝ) ^ n ≤ A₀ * B ^ n / n.factorial * (r : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (hc n) (by positivity)
      _ = A₀ * (B ^ n * (r : ℝ) ^ n / n.factorial) := by ring
  have hball := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  rw [hrad] at hball
  have hdiff : Differentiable ℂ p.sum := fun x ↦
    (hball.analyticAt_of_mem (by simp)).differentiableAt
  have hFbound : ∀ K, ‖p.sum K‖ ≤ A₀ * Real.exp (B * ‖K‖) :=
    norm_ofScalars_sum_le_of_bound c A₀ B hc
  have hexp : ∀ K : ℂ, A₀ * Real.exp (B * (‖K‖ + 1)) = A₀ * Real.exp B * Real.exp (B * ‖K‖) :=
    fun K ↦ by rw [mul_add, mul_one, Real.exp_add]; ring
  refine ⟨p.sum, A₀ * Real.exp B, B, hdiff, ?_, by positivity, by linarith, fun K ↦ ⟨?_, ?_⟩⟩
  · have h1 := hball.hasFPowerSeriesAt.sub hg.hasFPowerSeriesAt
    rw [sub_self] at h1
    exact h1.eventually_eq_zero.mono fun x hx ↦ sub_eq_zero.1 hx
  · calc ‖p.sum K‖ ≤ A₀ * Real.exp (B * ‖K‖) := hFbound K
      _ ≤ A₀ * Real.exp (B * (‖K‖ + 1)) := by gcongr; linarith
      _ = A₀ * Real.exp B * Real.exp (B * ‖K‖) := hexp K
  · have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := K) one_pos
      hdiff.diffContOnCl (C := A₀ * Real.exp B * Real.exp (B * ‖K‖)) fun z hz ↦ by
        have hz' : ‖z‖ ≤ ‖K‖ + 1 := by
          rw [mem_sphere_iff_norm] at hz
          calc ‖z‖ = ‖(z - K) + K‖ := by rw [sub_add_cancel]
            _ ≤ ‖z - K‖ + ‖K‖ := norm_add_le _ _
            _ = ‖K‖ + 1 := by rw [hz, add_comm]
        calc ‖p.sum z‖ ≤ A₀ * Real.exp (B * ‖z‖) := hFbound z
          _ ≤ A₀ * Real.exp (B * (‖K‖ + 1)) := by gcongr
          _ = A₀ * Real.exp B * Real.exp (B * ‖K‖) := hexp K
    simpa using hd

end Ising3D
