import Ising.Shared.Foundations.Prelude

/-!
# Integer Taylor coefficients of a function with bounded derivative on the unit disc
-/

namespace Ising3D

/-- If a function holomorphic on the open unit disc has bounded derivative there and its Taylor
coefficients at `0` are integers, then all but finitely many of these coefficients vanish. -/
theorem eventually_zero_of_bounded_deriv (a : ℕ → ℤ) (H : ℂ → ℂ) (C : ℝ)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 1))
    (hC : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv H z‖ ≤ C)
    (hT : ∀ n : ℕ, iteratedDeriv n H 0 = (n.factorial : ℂ) * (a n : ℂ)) :
    ∃ N : ℕ, ∀ n ≥ N, a n = 0 := by
  have hD : DifferentiableOn ℂ (deriv H) (Metric.ball 0 1) := hH.deriv Metric.isOpen_ball
  have key : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * |(a (k + 1) : ℝ)| ≤ C := by
    intro k
    have hbound : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ((k + 1 : ℕ) : ℝ) * |(a (k + 1) : ℝ)| * ρ ^ k ≤ C := by
      rintro ρ ⟨hρ0, hρ1⟩
      have hcl : DiffContOnCl ℂ (deriv H) (Metric.ball 0 ρ) :=
        hD.diffContOnCl_ball (Metric.closedBall_subset_ball hρ1)
      have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖deriv H z‖ ≤ C := fun z hz ↦
        hC z (Metric.closedBall_subset_ball hρ1 (Metric.sphere_subset_closedBall hz))
      have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hρ0 hcl hsph
      rw [← iteratedDeriv_succ', hT (k + 1), norm_mul, Complex.norm_natCast,
        Complex.norm_intCast, le_div_iff₀ (pow_pos hρ0 k), Nat.factorial_succ,
        Nat.cast_mul] at h
      have hk : (0 : ℝ) < k.factorial := by positivity
      have h' : (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * |(a (k + 1) : ℝ)| * ρ ^ k) ≤
          k.factorial * C := by
        linarith
      exact le_of_mul_le_mul_left h' hk
    have hcont : Continuous (fun ρ : ℝ ↦ ((k + 1 : ℕ) : ℝ) * |(a (k + 1) : ℝ)| * ρ ^ k) := by
      fun_prop
    have hlim : Filter.Tendsto (fun ρ : ℝ ↦ ((k + 1 : ℕ) : ℝ) * |(a (k + 1) : ℝ)| * ρ ^ k)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (((k + 1 : ℕ) : ℝ) * |(a (k + 1) : ℝ)|)) := by
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
    exact hbound ρ hρ
  refine ⟨⌈C⌉₊ + 1, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  by_contra hne
  have h1 : (1 : ℝ) ≤ |(a (k + 1) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  have hCk : C < ((k + 1 : ℕ) : ℝ) := by
    have hle : ⌈C⌉₊ ≤ k := by omega
    have hc : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
    have hk : (⌈C⌉₊ : ℝ) ≤ k := by exact_mod_cast hle
    push_cast
    linarith
  have := key k
  nlinarith

end Ising3D
