import Ising.Shared.Foundations.Prelude

/-!
# Stage ExAB: moments of probability measures on `[0,1]`, determinacy, weak convergence

Generic real analysis behind tex 639-644 of `cubic_ising_onsager.tex` ("Why the representation
holds across the transition"). The setting of the whole stage is a Borel probability measure `ν`
on `ℝ` carried by `[0,1]`, written `IsProbabilityMeasure ν` and `ν (Set.Icc 0 1)ᶜ = 0`, with
moments `M_n = ∫ t^n dν` (`exAB_moment`).

* `exAB_determinacy`: two such measures with the same moments `M_n`, `n ≥ 1`, are equal (the
  determinate Hausdorff moment problem, by polynomial approximation on `[0,1]`).
* `exAB_weak_convergence`: if the moments of `ν_i` converge to those of `ν` along a filter, then
  `ν_i → ν` weakly (in `ProbabilityMeasure ℝ`).
* `exAB_eq_dirac_zero`: if `M_1 = 0` then `ν = δ_0`.

Nothing here refers to the Ising model.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Ising3D

/-- The `n`-th moment `M_n = ∫ t^n dν` of a measure on the real line (tex 641-643, the first
equality of `ons:moment`). -/
noncomputable def exAB_moment (ν : Measure ℝ) (n : ℕ) : ℝ := ∫ t, t ^ n ∂ν

/-- A measure with `ν([0,1]ᶜ) = 0` is carried by `[0,1]`: almost every point lies in `[0,1]`. -/
theorem exAB_ae_mem (ν : Measure ℝ) (hν : ν (Set.Icc 0 1)ᶜ = 0) :
    ∀ᵐ t ∂ν, t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  exact hν

/-- A measurable function bounded by `C` on `[0,1]` is integrable for a finite measure carried by
`[0,1]`. -/
theorem exAB_integrable_of_bound (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (f : ℝ → ℝ) (hf : AEStronglyMeasurable f ν) (C : ℝ)
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ C) : Integrable f ν := by
  refine Integrable.of_bound hf C ?_
  filter_upwards [exAB_ae_mem ν hν] with t ht
  exact hC t ht

/-- The monomials `t^n` are integrable for a finite measure carried by `[0,1]`. -/
theorem exAB_integrable_pow (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (n : ℕ) : Integrable (fun t : ℝ ↦ t ^ n) ν := by
  refine exAB_integrable_of_bound ν hν _ (by fun_prop) 1 fun t ht ↦ ?_
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg t) (by rw [abs_of_nonneg ht.1]; exact ht.2)

/-- `M_0 = 1` for a probability measure. -/
theorem exAB_moment_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] : exAB_moment ν 0 = 1 := by
  simp [exAB_moment]

/-- `M_n ≥ 0` for a measure carried by `[0,1]`. -/
theorem exAB_moment_nonneg (ν : Measure ℝ) (hν : ν (Set.Icc 0 1)ᶜ = 0) (n : ℕ) :
    0 ≤ exAB_moment ν n := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [exAB_ae_mem ν hν] with t ht
  exact pow_nonneg ht.1 n

/-- The moments are nonincreasing: `M_{n+1} ≤ M_n`. -/
theorem exAB_moment_succ_le (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (n : ℕ) : exAB_moment ν (n + 1) ≤ exAB_moment ν n := by
  refine integral_mono_ae (exAB_integrable_pow ν hν _) (exAB_integrable_pow ν hν _) ?_
  filter_upwards [exAB_ae_mem ν hν] with t ht
  exact pow_le_pow_of_le_one ht.1 ht.2 (Nat.le_succ n)

/-- The moments form an antitone sequence. -/
theorem exAB_moment_antitone (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0) :
    Antitone (exAB_moment ν) :=
  antitone_nat_of_succ_le (exAB_moment_succ_le ν hν)

/-- `M_n ≤ 1` for a probability measure carried by `[0,1]` (tex 668, "since `M_n ≤ 1`"). -/
theorem exAB_moment_le_one (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (n : ℕ) : exAB_moment ν n ≤ 1 := by
  have h := exAB_moment_antitone ν hν (Nat.zero_le n)
  rwa [exAB_moment_zero] at h

/-- The integral of a polynomial is the corresponding combination of moments:
`∫ p dν = ∑_k p_k M_k`. -/
theorem exAB_integral_polynomial (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (p : Polynomial ℝ) :
    ∫ t, p.eval t ∂ν = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * exAB_moment ν k := by
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ fun k _ ↦ (exAB_integrable_pow ν hν k).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, exAB_moment]

/-- Two integrable functions that are `ε`-close on `[0,1]` have `ε`-close integrals against a
probability measure carried by `[0,1]`. -/
theorem exAB_abs_integral_sub_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (f g : ℝ → ℝ) (hf : Integrable f ν) (hg : Integrable g ν)
    (ε : ℝ) (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - g t| ≤ ε) :
    |∫ t, f t ∂ν - ∫ t, g t ∂ν| ≤ ε := by
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  have hb : ∀ᵐ t ∂ν, ‖f t - g t‖ ≤ ε := by
    filter_upwards [exAB_ae_mem ν hν] with t ht
    exact h t ht
  simpa using norm_integral_le_of_norm_le_const hb

/-- The integral of a polynomial against a probability measure carried by `[0,1]` depends only
on the moments `M_n`, `n ≥ 1`. -/
theorem exAB_integral_polynomial_congr (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : μ (Set.Icc 0 1)ᶜ = 0) (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (h : ∀ n : ℕ, 1 ≤ n → exAB_moment μ n = exAB_moment ν n) (p : Polynomial ℝ) :
    ∫ t, p.eval t ∂μ = ∫ t, p.eval t ∂ν := by
  rw [exAB_integral_polynomial μ hμ, exAB_integral_polynomial ν hν]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [exAB_moment_zero, exAB_moment_zero]
  · rw [h k hk]

/-- **Determinacy of the Hausdorff moment problem (tex 640, 644).** Two probability measures
carried by `[0,1]` with the same moments `M_n` for all `n ≥ 1` are equal: "the moments determine
the measure uniquely". The proof is the paper's: polynomial approximation of continuous functions
on `[0,1]`. -/
theorem exAB_determinacy (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (h : ∀ n : ℕ, 1 ≤ n → exAB_moment μ n = exAB_moment ν n) : μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f f.continuous.continuousOn
    (ε / 2) (half_pos hε)
  have hpm : Measurable fun t : ℝ ↦ p.eval t := p.continuous.measurable
  have hpi : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], ρ (Set.Icc 0 1)ᶜ = 0 →
      Integrable (fun t : ℝ ↦ p.eval t) ρ := by
    intro ρ _ hρ
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (p.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
    exact exAB_integrable_of_bound ρ hρ _ hpm.aestronglyMeasurable C hC
  have h1 := exAB_abs_integral_sub_le μ hμ (fun t ↦ f t) (fun t ↦ p.eval t)
    (f.integrable μ) (hpi μ hμ) (ε / 2) fun t ht ↦ by
      rw [abs_sub_comm]
      exact (hp t ht).le
  have h2 := exAB_abs_integral_sub_le ν hν (fun t ↦ p.eval t) (fun t ↦ f t)
    (hpi ν hν) (f.integrable ν) (ε / 2) fun t ht ↦ (hp t ht).le
  rw [exAB_integral_polynomial_congr μ ν hμ hν h p] at h1
  rw [Real.dist_eq]
  calc |∫ t, f t ∂μ - ∫ t, f t ∂ν|
      = |(∫ t, f t ∂μ - ∫ t, p.eval t ∂ν) + (∫ t, p.eval t ∂ν - ∫ t, f t ∂ν)| := by
        congr 1
        ring
    _ ≤ |∫ t, f t ∂μ - ∫ t, p.eval t ∂ν| + |∫ t, p.eval t ∂ν - ∫ t, f t ∂ν| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-- **Weak convergence from convergence of moments (tex 640).** Let `ν_i` and `ν` be probability
measures on `ℝ` carried by `[0,1]` (eventually along the filter for the `ν_i`). If every moment
`M_n(ν_i)`, `n ≥ 1`, converges to `M_n(ν)` along the filter, then `ν_i → ν` weakly, i.e. in the
topology of `ProbabilityMeasure ℝ`. In the paper the moments of the torus measures are eventually
equal to those of the limit; this is the step "all subsequential limits agree". -/
theorem exAB_weak_convergence {ι : Type*} (l : Filter ι) (νs : ι → ProbabilityMeasure ℝ)
    (ν : ProbabilityMeasure ℝ)
    (hs : ∀ᶠ i in l, (νs i : Measure ℝ) (Set.Icc 0 1)ᶜ = 0)
    (hν : (ν : Measure ℝ) (Set.Icc 0 1)ᶜ = 0)
    (h : ∀ n : ℕ, 1 ≤ n → Tendsto (fun i ↦ exAB_moment (νs i : Measure ℝ) n) l
      (𝓝 (exAB_moment (ν : Measure ℝ) n))) :
    Tendsto νs l (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f f.continuous.continuousOn
    (ε / 3) (by positivity)
  have hpm : Measurable fun t : ℝ ↦ p.eval t := p.continuous.measurable
  have hpi : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], ρ (Set.Icc 0 1)ᶜ = 0 →
      Integrable (fun t : ℝ ↦ p.eval t) ρ := by
    intro ρ _ hρ
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (p.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
    exact exAB_integrable_of_bound ρ hρ _ hpm.aestronglyMeasurable C hC
  have hsum : Tendsto (fun i ↦ ∑ k ∈ Finset.range (p.natDegree + 1),
      p.coeff k * exAB_moment (νs i : Measure ℝ) k) l
      (𝓝 (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * exAB_moment (ν : Measure ℝ) k)) := by
    refine tendsto_finsetSum _ fun k _ ↦ Tendsto.const_mul _ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [exAB_moment_zero]
      exact tendsto_const_nhds
    · exact h k hk
  rw [← exAB_integral_polynomial (ν : Measure ℝ) hν p] at hsum
  filter_upwards [hs, (Metric.tendsto_nhds.1 hsum) (ε / 3) (by positivity)] with i hi hpi3
  rw [← exAB_integral_polynomial (νs i : Measure ℝ) hi p, Real.dist_eq] at hpi3
  have h1 := exAB_abs_integral_sub_le (νs i : Measure ℝ) hi (fun t ↦ f t) (fun t ↦ p.eval t)
    (f.integrable _) (hpi _ hi) (ε / 3) fun t ht ↦ by
      rw [abs_sub_comm]
      exact (hp t ht).le
  have h2 := exAB_abs_integral_sub_le (ν : Measure ℝ) hν (fun t ↦ p.eval t) (fun t ↦ f t)
    (hpi _ hν) (f.integrable _) (ε / 3) fun t ht ↦ (hp t ht).le
  rw [Real.dist_eq]
  calc |∫ t, f t ∂(νs i : Measure ℝ) - ∫ t, f t ∂(ν : Measure ℝ)|
      = |(∫ t, f t ∂(νs i : Measure ℝ) - ∫ t, p.eval t ∂(νs i : Measure ℝ)) +
          (∫ t, p.eval t ∂(νs i : Measure ℝ) - ∫ t, p.eval t ∂(ν : Measure ℝ)) +
          (∫ t, p.eval t ∂(ν : Measure ℝ) - ∫ t, f t ∂(ν : Measure ℝ))| := by
        congr 1
        ring
    _ ≤ |∫ t, f t ∂(νs i : Measure ℝ) - ∫ t, p.eval t ∂(νs i : Measure ℝ)| +
          |∫ t, p.eval t ∂(νs i : Measure ℝ) - ∫ t, p.eval t ∂(ν : Measure ℝ)| +
          |∫ t, p.eval t ∂(ν : Measure ℝ) - ∫ t, f t ∂(ν : Measure ℝ)| := abs_add_three _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- If `M_1 = 0` then all positive moments vanish (tex 3963). -/
theorem exAB_moment_eq_zero (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (h1 : exAB_moment ν 1 = 0) (n : ℕ) (hn : 1 ≤ n) : exAB_moment ν n = 0 :=
  le_antisymm (h1 ▸ exAB_moment_antitone ν hν hn) (exAB_moment_nonneg ν hν n)

/-- **The degenerate case (tex 640, "at `K = 0` it is `δ_0`").** A probability measure carried by
`[0,1]` with `M_1 = 0` is the point mass at `0`. -/
theorem exAB_eq_dirac_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (h1 : exAB_moment ν 1 = 0) : ν = Measure.dirac 0 := by
  refine exAB_determinacy ν (Measure.dirac 0) hν (by simp) fun n hn ↦ ?_
  rw [exAB_moment_eq_zero ν hν h1 n hn, exAB_moment, integral_dirac]
  exact (zero_pow (by omega)).symm

end Ising3D
