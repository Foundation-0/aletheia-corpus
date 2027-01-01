import Ising.PaperII.Pressure.Analyticity.Zero
import Ising.PaperII.Arithmetic.Folding.Clauses
import Ising.PaperII.Supplements.Sections.ClausesA
import Ising.PaperII.Moments.Heights.Main

set_option autoImplicit false

/-!
# Paper II, appendix B: Lee-Yang moments constrain the rows further

Short assertions of the running text and steps of proofs. Statements and proofs by the independent
auditor of 2026-12-16, who compared every sentence of the appendices with the library. Each
docstring names the passage.
-/

namespace Ising3D

open Filter Topology Polynomial MeasureTheory

/-- Monomials are integrable against a finite measure carried by `[0, 1]`. -/
theorem p2X_aux_integrable (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ C) :
    Integrable f ν := by
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [compl_mem_ae_iff.2 hν] with x hx
  rw [compl_compl] at hx
  exact hC x hx

/-- Two finite measures on `[0, 1]` with the same moments from some order on have the same
moments of all orders `n ≥ 1`. -/
theorem p2X_aux_moments (ν μ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (hμ : μ (Set.Icc 0 1)ᶜ = 0) (N : ℕ)
    (h : ∀ n, N ≤ n → ∫ x, x ^ n ∂ν = ∫ x, x ^ n ∂μ) (n : ℕ) (hn : 1 ≤ n) :
    ∫ x, x ^ n ∂ν = ∫ x, x ^ n ∂μ := by
  have hpowint : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], ρ (Set.Icc 0 1)ᶜ = 0 → ∀ m : ℕ,
      Integrable (fun x : ℝ ↦ x ^ m) ρ := fun ρ _ hρ m ↦
    p2X_aux_integrable ρ hρ _ (continuous_pow m) 1 fun x hx ↦ by
      rw [abs_of_nonneg (pow_nonneg hx.1 m)]; exact pow_le_one₀ hx.1 hx.2
  -- polynomials divisible by `x^N`
  have hpoly : ∀ Q : ℝ[X], ∫ x, x ^ N * Q.eval x ∂ν = ∫ x, x ^ N * Q.eval x ∂μ := by
    intro Q
    have h1 : ∀ x : ℝ, x ^ N * Q.eval x =
        ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * x ^ (N + i) := by
      intro x
      rw [eval_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [h1]
    rw [integral_finsetSum _ fun i _ ↦ (hpowint ν hν _).const_mul _,
      integral_finsetSum _ fun i _ ↦ (hpowint μ hμ _).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_const_mul, h _ (by omega)]
  -- approximation of `x^n`
  let p : ℕ → ℝ → ℝ := fun k x ↦ x ^ n * (1 - (1 - x) ^ k) ^ N
  have hlim : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], ρ (Set.Icc 0 1)ᶜ = 0 →
      Tendsto (fun k ↦ ∫ x, p k x ∂ρ) atTop (𝓝 (∫ x, x ^ n ∂ρ)) := by
    intro ρ _ hρ
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (by fun_prop : Continuous (p k)).aestronglyMeasurable) (integrable_const 1)
      (fun k ↦ ?_) ?_
    · filter_upwards [compl_mem_ae_iff.2 hρ] with x hx
      rw [compl_compl] at hx
      have h1 : 0 ≤ (1 - x) ^ k := pow_nonneg (by linarith [hx.2]) k
      have h2 : (1 - x) ^ k ≤ 1 := pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1])
      have h3 : 0 ≤ (1 - (1 - x) ^ k) ^ N := pow_nonneg (by linarith) N
      have h4 : (1 - (1 - x) ^ k) ^ N ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h5 : 0 ≤ x ^ n := pow_nonneg hx.1 n
      have h6 : x ^ n ≤ 1 := pow_le_one₀ hx.1 hx.2
      rw [Real.norm_of_nonneg (mul_nonneg h5 h3)]
      exact (mul_le_of_le_one_right h5 h4).trans h6
    · filter_upwards [compl_mem_ae_iff.2 hρ] with x hx
      rw [compl_compl] at hx
      rcases hx.1.eq_or_lt with h0 | h0
      · subst h0
        simp only [p]
        rw [zero_pow (by omega)]
        simp
      · have h1 : Tendsto (fun k : ℕ ↦ (1 - x) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hx.2]) (by linarith)
        have h2 := ((h1.const_sub 1).pow N).const_mul (x ^ n)
        rw [sub_zero, one_pow, mul_one] at h2
        exact h2
  -- `p k` is divisible by `x^N`
  have hdiv : ∀ k, ∃ Q : ℝ[X], ∀ x, p k x = x ^ N * Q.eval x := by
    intro k
    have h1 : (X : ℝ[X]) ∣ 1 - (1 - X) ^ k := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      simp
    obtain ⟨Q, hQ⟩ := h1
    refine ⟨X ^ n * Q ^ N, fun x ↦ ?_⟩
    have h2 : 1 - (1 - x) ^ k = x * Q.eval x := by
      have := congrArg (Polynomial.eval x) hQ
      simpa using this
    simp only [p]
    rw [h2, eval_mul, eval_pow, eval_pow, eval_X]
    ring
  have heq : ∀ k, ∫ x, p k x ∂ν = ∫ x, p k x ∂μ := by
    intro k
    obtain ⟨Q, hQ⟩ := hdiv k
    simp only [hQ]
    exact hpoly Q
  have h1 := hlim ν hν
  simp only [heq] at h1
  exact tendsto_nhds_unique h1 (hlim μ hμ)

/-- (Appendix B, l.703-706) "The zero-field restriction with these bounds thus admits different
formal extensions. A representation of the modified coefficients as moments of the Lee–Yang
zeros would impose further constraints": at every temperature `0 < y < 1` no finite measure on
`[0, 1]` has the moments `m_n = 2 ξ₀^n (B_n + ΔB_n)(y)`, `n ≥ 1`, of the modified rows, while
the rows `B_n` have the moments of the measure `ν_y`. -/
theorem p2X_modified_rows_no_measure (K : ℝ) (hK : 0 < K) (r : ℕ) (hr : 1 ≤ r) :
    (∀ n : ℕ, 1 ≤ n → ∫ x, x ^ n ∂(exAH_nu K) =
      2 * exAE_d K ^ n * aeval (exAE_y K) (exAE_B n)) ∧
    ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν (Set.Icc 0 1)ᶜ = 0 →
      ¬ ∀ n : ℕ, 1 ≤ n → ∫ x, x ^ n ∂ν =
        2 * exAE_d K ^ n * aeval (exAE_y K) (p2M_Balt r n) := by
  have hy1 : exAE_y K < 1 := (p2Y_variable_ranges.1 K hK).2.1
  have hd : 0 < exAE_d K := by rw [exAE_d]; linarith
  have h0 : ∀ n : ℕ, 1 ≤ n → ∫ x, x ^ n ∂(exAH_nu K) =
      2 * exAE_d K ^ n * aeval (exAE_y K) (exAE_B n) := by
    intro n hn
    rw [exAH_nu_moment_C K hK.le n hn]
    have h1 : exAE_C n = (1 - X) ^ n * exAE_B n := (exAE_main_J36 n hn).2.1
    rw [h1, map_mul, map_pow, map_sub, map_one, aeval_X, exAE_d, div_pow]
    ring
  refine ⟨h0, fun ν _ hν h ↦ ?_⟩
  have hprob := exAH_nu_isProbabilityMeasure K hK.le
  have h1 := p2X_aux_moments ν (exAH_nu K) hν (exAH_nu_support K) (r + 2) (fun n hn ↦ by
    rw [h n (by omega), h0 n (by omega), p2M_Balt_of_ne r n (by omega) (by omega)]) r hr
  rw [h r hr, h0 r hr, p2M_Balt_self, map_add, mul_add, add_eq_left, map_mul, map_sub, map_one,
    aeval_X, aeval_C] at h1
  have h2 : (0 : ℝ) < r := by exact_mod_cast hr
  have h3 : (algebraMap ℤ ℝ) (r : ℤ) = r := by simp
  rw [h3] at h1
  have : 0 < 2 * exAE_d K ^ r * ((r : ℝ) * (1 - exAE_y K)) := by
    have := sub_pos.2 hy1
    positivity
  linarith

end Ising3D
