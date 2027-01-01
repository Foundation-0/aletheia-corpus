import Ising.Shared.Analysis.PowerSeries.LineLogSeries
import Ising.Shared.Lattice.Currents.CurrentExpansion

/-!
# The logarithm of the even-subgraph polynomial as a multivariable power series
-/

namespace Ising3D

/-- The geometric majorant `θ^{|m|}` is summable over the monomials. -/
theorem summable_pow_degree (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    Summable fun m : Fin 3 →₀ ℕ ↦ θ ^ m.degree := by
  have h := summable_pi_prod_of_nonneg (fun (_ : Fin 3) (k : ℕ) ↦ θ ^ k)
    (fun _ k ↦ pow_nonneg hθ0 k) fun _ ↦ summable_geometric_of_lt_one hθ0 hθ
  refine ((Finsupp.equivFunOnFinite (α := Fin 3) (M := ℕ)).summable_iff.mpr h).congr
    fun m ↦ ?_
  simp [Finsupp.degree_eq_sum, Finset.prod_pow_eq_pow_sum]

/-- Termwise bound inside a zero-free polydisc. -/
theorem abs_coeff_logSeries_mul_prod_le (G : Finset Bond) (ρ : Fin 3 → ℝ) (hρ : ∀ d, 0 < ρ d)
    (hzf : ∀ z : Fin 3 → ℂ, (∀ d, ‖z d‖ ≤ ρ d) → MvPolynomial.aeval z (halfPoly G) ≠ 0)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (t : Fin 3 → ℝ) (ht0 : ∀ d, 0 ≤ t d) (ht : ∀ d, t d ≤ θ * ρ d)
    (m : Fin 3 →₀ ℕ) :
    |((MvPowerSeries.coeff m (logSeries G) : ℚ) : ℝ) * ∏ d, t d ^ m d| ≤
      G.card * θ ^ m.degree := by
  have hc := abs_coeff_logSeries_mul_le G ρ hρ hzf m
  set c : ℝ := ((MvPowerSeries.coeff m (logSeries G) : ℚ) : ℝ)
  have hprod : ∏ d, t d ^ m d ≤ (∏ d, ρ d ^ m d) * θ ^ m.degree := by
    rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun d _ ↦ pow_nonneg (ht0 d) _) fun d _ ↦ ?_
    rw [← mul_pow, mul_comm]
    exact pow_le_pow_left₀ (ht0 d) (ht d) _
  rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun d _ ↦ pow_nonneg (ht0 d) _)]
  calc |c| * ∏ d, t d ^ m d ≤ |c| * ((∏ d, ρ d ^ m d) * θ ^ m.degree) :=
        mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    _ = (|c| * ∏ d, ρ d ^ m d) * θ ^ m.degree := by ring
    _ ≤ G.card * θ ^ m.degree := mul_le_mul_of_nonneg_right hc (pow_nonneg hθ0 _)

/-- At a nonnegative real point strictly inside a zero-free polydisc, the logarithm of the
even-subgraph polynomial is the sum of its formal logarithm. -/
theorem hasSum_log_halfPoly (G : Finset Bond) (ρ : Fin 3 → ℝ) (hρ : ∀ d, 0 < ρ d)
    (hzf : ∀ z : Fin 3 → ℂ, (∀ d, ‖z d‖ ≤ ρ d) → MvPolynomial.aeval z (halfPoly G) ≠ 0)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1) (t : Fin 3 → ℝ) (ht0 : ∀ d, 0 ≤ t d)
    (ht : ∀ d, t d ≤ θ * ρ d) :
    HasSum (fun m : Fin 3 →₀ ℕ ↦
        ((MvPowerSeries.coeff m (logSeries G) : ℚ) : ℝ) * ∏ d, t d ^ m d)
      (Real.log (MvPolynomial.aeval t (halfPoly G))) := by
  set f : (Fin 3 →₀ ℕ) → ℝ := fun m ↦
    ((MvPowerSeries.coeff m (logSeries G) : ℚ) : ℝ) * ∏ d, t d ^ m d
  have hs : Summable f := by
    refine ((summable_pow_degree θ hθ0 hθ).mul_left (G.card : ℝ)).of_norm_bounded
      fun m ↦ ?_
    rw [Real.norm_eq_abs]
    exact abs_coeff_logSeries_mul_prod_le G ρ hρ hzf θ hθ0 t ht0 ht m
  have hline : HasSum (fun n : ℕ ↦ ∑ e ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag n,
      f e) (∑' m, f m) := by
    refine (hs.hasSum.tsum_fiberwise Finsupp.degree).congr_fun fun n ↦ ?_
    have hset : Finsupp.degree ⁻¹' {n} =
        (((Finset.univ : Finset (Fin 3)).finsuppAntidiag n : Finset (Fin 3 →₀ ℕ)) :
          Set (Fin 3 →₀ ℕ)) := by
      ext e
      simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
    rw [hset, Finset.tsum_subtype']
  rw [(hasSum_log_halfPoly_line G ρ hρ hzf θ hθ0 hθ t ht0 ht).unique hline]
  exact hs.hasSum

end Ising3D
