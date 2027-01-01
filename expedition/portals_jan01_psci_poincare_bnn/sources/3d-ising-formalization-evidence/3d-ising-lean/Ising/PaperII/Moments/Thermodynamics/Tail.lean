import Ising.PaperII.Moments.Thermodynamics.Field
import Ising.PaperII.Moments.Measures.Bound
import Ising.PaperII.Moments.Measures.Gamma

/-!
# Stage ExAG: the tail of `ν_K`, the moment bound and the zero-field series

Tex 657-675 of `cubic_ising_onsager.tex` (inventory entries J47, J48, J49 and the series part of
J41), for the thermodynamic measure `ν_K = exAG_nu K`, `K ≥ 0`:

* `exAG_tail`, `exAG_tail_min`, `exAG_nu_no_atom`: (ons:measure-tail)
  `ν_K([1 - s₀, 1]) ≤ min(1, 2√s₀)` for `0 < s₀ ≤ 1`, uniformly in `K`, and no atom at `1`;
* `exAG_moment_bound`, `exAG_moment_chain`: (ons:moment-bound) `0 ≤ M_n(K) ≤ min(1, √(π/n))`,
  with the chain of tex 662-667;
* `exAG_log_expansion`: (ons:log-expansion) `-∫ log(1 - λ) dν_K = Σ M_n(K)/n < ∞`;
* `exAG_zero_field`: the zero-field limit `ψ₃(K) = 3K + log 2 + ½ ∫ log(1 - λ) dν_K`;
* `exAG_series_M`, `exAG_series_B`: (ons:series) in `B_n` form,
  `ψ₃(K) = 3K + log 2 - Σ_{n ≥ 1} d(K)^n B_n(y)/n`;
* `exAG_series_remainder`, `exAG_series_tail`: (ons:tail) in `B_n` form, the truncation error
  lies between `0` and `½ √π Σ_{n > N} n^{-3/2} ≤ √(π/N)`;
* `exAG_field_pressure_all`: (ons:field-pressure) for every real field `h` (used by stage ExAP).

The generic real analysis is that of stage ExAB, applied to `ν_K`; the tail estimate is its
hypothesis `htail`.
-/

open Filter Topology MeasureTheory Polynomial

set_option autoImplicit false

namespace Ising3D

/-- **(ons:measure-tail), tex 657-660, in the form used by stage ExAB.** For `K ≥ 0` and
`0 < s ≤ 1`: `ν_K([1 - s, 1]) ≤ 2√s`. Proof of the paper: choose `u = tanh h = √s` in
(ons:field-mag); on `λ ≥ 1 - s` the denominator `1 - λ(1 - s)` is at most `2s`, and
`m(K, h) ≤ 1`. For `s = 1` the bound is trivial. -/
theorem exAG_tail (K : ℝ) (hK : 0 ≤ K) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (exAG_nu K).real (Set.Icc (1 - s) 1) ≤ 2 * Real.sqrt s := by
  rcases hs1.eq_or_lt with rfl | hs1
  · rw [Real.sqrt_one]
    linarith [measureReal_le_one (μ := exAG_nu K) (s := Set.Icc ((1 : ℝ) - 1) 1)]
  have hu0 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hu1 : Real.sqrt s < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using hs1
  have husq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
  have hh : 0 < Real.artanh (Real.sqrt s) := Real.artanh_pos ⟨hu0, hu1⟩
  have hth : Real.tanh (Real.artanh (Real.sqrt s)) = Real.sqrt s :=
    Real.tanh_artanh ⟨by linarith, hu1⟩
  obtain ⟨hint, hmag⟩ := exAG_mag_formula K hK _ hh
  rw [hth, husq] at hint hmag
  have hle := (exAG_mag_bounds K hK _ hh).2
  rw [hmag] at hle
  have hlow : (exAG_nu K).real (Set.Icc (1 - s) 1) / (2 * s) ≤
      ∫ t, 1 / (1 - t * (1 - s)) ∂(exAG_nu K) := by
    have h1 : ∫ t, (Set.Icc (1 - s) 1).indicator (fun _ : ℝ ↦ 1 / (2 * s)) t ∂(exAG_nu K) =
        (exAG_nu K).real (Set.Icc (1 - s) 1) / (2 * s) := by
      rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
      ring
    rw [← h1]
    refine integral_mono_ae ((integrable_const _).indicator measurableSet_Icc) hint ?_
    filter_upwards [exAB_ae_mem (exAG_nu K) (exAG_nu_support K)] with t ht
    by_cases hts : t ∈ Set.Icc (1 - s) 1
    · rw [Set.indicator_of_mem hts]
      have hpos : 0 < 1 - t * (1 - s) := by nlinarith [hts.1, hts.2]
      rw [div_le_div_iff₀ (by positivity) hpos]
      nlinarith [hts.1, hts.2]
    · rw [Set.indicator_of_notMem hts]
      have hpos : 0 < 1 - t * (1 - s) := by nlinarith [ht.1, ht.2]
      positivity
  have h2 : Real.sqrt s * ((exAG_nu K).real (Set.Icc (1 - s) 1) / (2 * s)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hlow hu0.le).trans hle
  have h3 : ∀ r : ℝ, 0 < r → ∀ R : ℝ, r * (R / (2 * r ^ 2)) = R / (2 * r) := by
    intro r hr R
    field_simp
  have h4 := h3 (Real.sqrt s) hu0 ((exAG_nu K).real (Set.Icc (1 - s) 1))
  rw [husq] at h4
  rw [h4, div_le_one (by positivity)] at h2
  exact h2

/-- **Inventory entry J47: (ons:measure-tail), tex 657-660.** For `K ≥ 0` and `0 < s₀ ≤ 1`:
`ν_K([1 - s₀, 1]) ≤ min(1, 2√s₀)`; the estimate is uniform in `K`. -/
theorem exAG_tail_min (K : ℝ) (hK : 0 ≤ K) (s₀ : ℝ) (h0 : 0 < s₀) (h1 : s₀ ≤ 1) :
    (exAG_nu K (Set.Icc (1 - s₀) 1)).toReal ≤ min 1 (2 * Real.sqrt s₀) :=
  le_min measureReal_le_one (exAG_tail K hK s₀ h0 h1)

/-- `Σ_{n ≥ 1} M_n(K)/n < ∞` for `K ≥ 0` (tex 673). -/
theorem exAG_summable_M (K : ℝ) (hK : 0 ≤ K) :
    Summable fun n : ℕ ↦ exAE_M (n + 1) K / (n + 1) := by
  have h := exAB_summable_moment_div (exAG_nu K) (exAG_nu_support K) (exAG_tail K hK)
  simpa only [exAG_moment_eq K hK] using h

/-- **No atom at `1` (tex 660: "the estimate excludes an atom at `1`").** For `K ≥ 0`,
`ν_K({1}) = 0`. -/
theorem exAG_nu_no_atom (K : ℝ) (hK : 0 ≤ K) : exAG_nu K {1} = 0 :=
  (exAB_log_expansion_of_tail (exAG_nu K) (exAG_nu_support K) (exAG_tail K hK)).1

/-- **The thermodynamic measure (tex 639-644 and 657-660; inventory entries J43, bulk part, and
J47).** For `K ≥ 0`: `ν_K = exAG_nu K` is a probability measure carried by `[0,1]`; its moments
are `∫ λ^n dν_K = M_n(K)` for every `n ≥ 0` (`M_0 = 1`, `M_n = 2 d^n B_n(y)`); it is the only
probability measure carried by `[0,1]` whose moments of order `n ≥ 1` are the `M_n(K)`;
(ons:measure-tail) `ν_K([1 - s₀, 1]) ≤ min(1, 2√s₀)` for `0 < s₀ ≤ 1`; and `ν_K` has no atom at
`1`. -/
theorem exAG_measure (K : ℝ) (hK : 0 ≤ K) :
    IsProbabilityMeasure (exAG_nu K) ∧ exAG_nu K (Set.Icc 0 1)ᶜ = 0 ∧
    (∀ n : ℕ, ∫ t, t ^ n ∂(exAG_nu K) = exAE_M n K) ∧
    (∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν (Set.Icc 0 1)ᶜ = 0 →
      (∀ n : ℕ, 1 ≤ n → ∫ t, t ^ n ∂ν = exAE_M n K) → ν = exAG_nu K) ∧
    (∀ s₀ : ℝ, 0 < s₀ → s₀ ≤ 1 →
      (exAG_nu K (Set.Icc (1 - s₀) 1)).toReal ≤ min 1 (2 * Real.sqrt s₀)) ∧
    exAG_nu K {1} = 0 :=
  ⟨inferInstance, exAG_nu_support K, fun n ↦ exAG_nu_moment K hK n,
    fun ν _ hν h ↦ exAG_nu_unique K hK ν hν h, fun s₀ h0 h1 ↦ exAG_tail_min K hK s₀ h0 h1,
    exAG_nu_no_atom K hK⟩

/-- **(ons:moment-bound), tex 626-628 and 668.** For `K ≥ 0` and `n ≥ 1`:
`0 ≤ M_n(K) ≤ min(1, √(π/n))`. -/
theorem exAG_moment_bound (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ exAE_M n K ∧ exAE_M n K ≤ min 1 (Real.sqrt (Real.pi / n)) := by
  have h := exAB_moment_bound (exAG_nu K) (exAG_nu_support K) (exAG_tail K hK) n hn
  rwa [exAG_moment_eq K hK] at h

/-- **Inventory entry J48: integration of the distribution tail, tex 661-668.** For `K ≥ 0`
and `n ≥ 1`:
`M_n(K) = n ∫_0^1 a^{n-1} ν_K([a,1]) da ≤ 2n ∫_0^1 a^{n-1} √(1-a) da
  = √π Γ(n+1)/Γ(n+3/2) ≤ √(π/n)`, the log-convexity inequality
`Γ(n+1)² ≤ Γ(n+1/2) Γ(n+3/2)` used in the last step, and `0 ≤ M_n(K) ≤ min(1, √(π/n))`. -/
theorem exAG_moment_chain (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    exAE_M n K = n * ∫ a in (0 : ℝ)..1, a ^ (n - 1) * (exAG_nu K).real (Set.Icc a 1) ∧
    exAE_M n K ≤ 2 * (n : ℝ) * ∫ a in (0 : ℝ)..1, a ^ (n - 1) * Real.sqrt (1 - a) ∧
    2 * (n : ℝ) * ∫ a in (0 : ℝ)..1, a ^ (n - 1) * Real.sqrt (1 - a) =
      Real.sqrt Real.pi * Real.Gamma (n + 1) / Real.Gamma (n + 3 / 2) ∧
    Real.sqrt Real.pi * Real.Gamma (n + 1) / Real.Gamma (n + 3 / 2) ≤ Real.sqrt (Real.pi / n) ∧
    Real.Gamma (n + 1) ^ 2 ≤ Real.Gamma (n + 1 / 2) * Real.Gamma (n + 3 / 2) ∧
    0 ≤ exAE_M n K ∧ exAE_M n K ≤ min 1 (Real.sqrt (Real.pi / n)) := by
  have h1 := exAB_layer_cake (exAG_nu K) (exAG_nu_support K) n hn
  have h2 := exAB_moment_le_beta (exAG_nu K) (exAG_nu_support K) (exAG_tail K hK) n hn
  rw [exAG_moment_eq K hK] at h1 h2
  exact ⟨h1, h2, exAB_beta_value n hn, exAB_gamma_ratio_le n hn, exAB_gamma_logconvex n,
    exAG_moment_bound K hK n hn⟩

/-- **(ons:log-expansion), tex 672-674.** For `K ≥ 0` the function `λ ↦ log(1 - λ)` is
`ν_K`-integrable and `-∫ log(1 - λ) dν_K(λ) = Σ_{n ≥ 1} M_n(K)/n` (a convergent series). -/
theorem exAG_log_expansion (K : ℝ) (hK : 0 ≤ K) :
    Integrable (fun t : ℝ ↦ Real.log (1 - t)) (exAG_nu K) ∧
    HasSum (fun n : ℕ ↦ exAE_M (n + 1) K / (n + 1)) (-∫ t, Real.log (1 - t) ∂(exAG_nu K)) := by
  have hs := exAB_summable_moment_div (exAG_nu K) (exAG_nu_support K) (exAG_tail K hK)
  have h := exAB_log_expansion_one (exAG_nu K) (exAG_nu_support K) hs
  refine ⟨h.2.1, ?_⟩
  simpa only [exAG_moment_eq K hK] using h.2.2

/-- As `h ↓ 0`, `sech² h → 1` from below. -/
theorem exAG_sech_sq_tendsto :
    Tendsto (fun h : ℝ ↦ 1 / Real.cosh h ^ 2) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : ContinuousAt (fun h : ℝ ↦ 1 / Real.cosh h ^ 2) 0 :=
      continuousAt_const.div (Real.continuous_cosh.continuousAt.pow 2) (by
        change Real.cosh 0 ^ 2 ≠ 0
        rw [Real.cosh_zero]
        norm_num)
    have h := hc.tendsto
    simp only [Real.cosh_zero, one_pow, div_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (exAG_one_div_cosh_sq_mem h (ne_of_gt hh)).2

/-- **The zero-field limit of (ons:field-pressure), tex 671-672.** For `K ≥ 0`:
`ψ₃(K) = 3K + log 2 + ½ ∫ log(1 - λ) dν_K(λ)`. -/
theorem exAG_zero_field (K : ℝ) (hK : 0 ≤ K) :
    isoPressure K = 3 * K + Real.log 2 + 1 / 2 * ∫ t, Real.log (1 - t) ∂(exAG_nu K) := by
  have hs := exAB_summable_moment_div (exAG_nu K) (exAG_nu_support K) (exAG_tail K hK)
  have hI := (exAB_log_integral_tendsto (exAG_nu K) (exAG_nu_support K) hs).comp
    exAG_sech_sq_tendsto
  have hlog : Tendsto (fun h : ℝ ↦ Real.log (2 * Real.cosh h)) (𝓝[>] 0) (𝓝 (Real.log 2)) := by
    have hc : ContinuousAt (fun h : ℝ ↦ Real.log (2 * Real.cosh h)) 0 :=
      (continuousAt_const.mul Real.continuous_cosh.continuousAt).log (by
        change 2 * Real.cosh 0 ≠ 0
        rw [Real.cosh_zero]
        norm_num)
    have h := hc.tendsto
    simp only [Real.cosh_zero, mul_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hG := (tendsto_const_nhds (x := 3 * K)).add hlog |>.add (hI.const_mul (1 / 2))
  refine tendsto_nhds_unique (exAG_pressure_tendsto_zero K) (hG.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (exAG_field_pressure_x K hK h hh).2.symm

/-- **(ons:series) in moment form.** For `K ≥ 0`:
`3K + log 2 - ψ₃(K) = ½ Σ_{n ≥ 1} M_n(K)/n`, as a convergent series. -/
theorem exAG_series_M (K : ℝ) (hK : 0 ≤ K) :
    HasSum (fun n : ℕ ↦ 1 / 2 * (exAE_M (n + 1) K / (n + 1)))
      (3 * K + Real.log 2 - isoPressure K) := by
  have h := (exAG_log_expansion K hK).2.mul_left (1 / 2)
  have e : 3 * K + Real.log 2 - isoPressure K =
      1 / 2 * -∫ t, Real.log (1 - t) ∂(exAG_nu K) := by
    rw [exAG_zero_field K hK]
    ring
  rwa [e]

/-- The `n`-th term of (ons:series): `½ M_n(K)/n = d(K)^n B_n(y)/n` (index `n + 1`). -/
theorem exAG_series_term (K : ℝ) (n : ℕ) :
    1 / 2 * (exAE_M (n + 1) K / (n + 1)) =
      exAE_d K ^ (n + 1) / (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)) := by
  rw [exAG_M_eq K (n + 1) (by omega)]
  ring

/-- **(ons:series) in `B_n` form, tex 620-624.** For `K ≥ 0`:
`ψ₃(K) = 3K + log 2 - Σ_{n ≥ 1} (d(K)^n/n) B_n(y)`, `y = e^{-4K}`, as a convergent series. -/
theorem exAG_series_B (K : ℝ) (hK : 0 ≤ K) :
    HasSum (fun n : ℕ ↦ exAE_d K ^ (n + 1) / (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)))
      (3 * K + Real.log 2 - isoPressure K) := by
  have h := exAG_series_M K hK
  simpa only [exAG_series_term] using h

/-- **(ons:tail) in `B_n` form, tex 630-634.** For `N ≥ 1` and `K ≥ 0`, the series (ons:series)
truncated at `n = N` satisfies `0 ≤ ψ_{3,N}(K) - ψ₃(K) ≤ √(π/N)`. -/
theorem exAG_series_remainder (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ (3 * K + Real.log 2 - ∑ n ∈ Finset.range N,
        exAE_d K ^ (n + 1) / (n + 1) * aeval (exAE_y K) (exAE_B (n + 1))) - isoPressure K ∧
    (3 * K + Real.log 2 - ∑ n ∈ Finset.range N,
        exAE_d K ^ (n + 1) / (n + 1) * aeval (exAE_y K) (exAE_B (n + 1))) - isoPressure K ≤
      Real.sqrt (Real.pi / N) := by
  have h := exAB_log_series_remainder (exAG_nu K) (exAG_nu_support K) (exAG_tail K hK) 1
    zero_le_one le_rfl N hN
  have e : (3 * K + Real.log 2 - ∑ n ∈ Finset.range N,
        exAE_d K ^ (n + 1) / (n + 1) * aeval (exAE_y K) (exAE_B (n + 1))) - isoPressure K =
      1 / 2 * (-∫ t, Real.log (1 - t * 1) ∂(exAG_nu K) - ∑ n ∈ Finset.range N,
        exAB_moment (exAG_nu K) (n + 1) * 1 ^ (n + 1) / (n + 1)) := by
    rw [exAG_zero_field K hK, mul_sub, Finset.mul_sum]
    simp only [mul_one, one_pow, exAG_moment_eq K hK, ← exAG_series_term]
    ring
  rw [e]
  exact h

/-- **The remainder of (ons:series), tex 675.** For `N ≥ 1` and `K ≥ 0` the truncation error is
the tail `½ Σ_{n > N} M_n(K)/n` (a convergent series), and
`½ Σ_{n > N} M_n(K)/n ≤ ½ √π Σ_{n > N} n^{-3/2} ≤ √(π/N)`. -/
theorem exAG_series_tail (K : ℝ) (hK : 0 ≤ K) (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun n : ℕ ↦ exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ)) ∧
    (3 * K + Real.log 2 - ∑ n ∈ Finset.range N,
        exAE_d K ^ (n + 1) / (n + 1) * aeval (exAE_y K) (exAE_B (n + 1))) - isoPressure K =
      1 / 2 * ∑' n : ℕ, exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ) ∧
    1 / 2 * ∑' n : ℕ, exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ) ≤
      1 / 2 * Real.sqrt Real.pi * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ∧
    1 / 2 * Real.sqrt Real.pi * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      Real.sqrt (Real.pi / N) := by
  have h := exAB_moment_tail_le (exAG_nu K) (exAG_nu_support K) (exAG_tail K hK) N hN 1
    zero_le_one le_rfl
  simp only [one_pow, mul_one, exAG_moment_eq K hK] at h
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2⟩
  have hB := (hasSum_nat_add_iff' N).2 (exAG_series_B K hK)
  have hM : HasSum (fun n : ℕ ↦ 1 / 2 * (exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ)))
      (1 / 2 * ∑' n : ℕ, exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ)) :=
    h.1.hasSum.mul_left (1 / 2)
  have hBM : (fun n : ℕ ↦ exAE_d K ^ (n + N + 1) / ((n + N : ℕ) + 1 : ℝ) *
      aeval (exAE_y K) (exAE_B (n + N + 1))) =
      fun n : ℕ ↦ 1 / 2 * (exAE_M (n + N + 1) K / ((n + N + 1 : ℕ) : ℝ)) := by
    funext n
    rw [← exAG_series_term K (n + N)]
    push_cast
    ring
  rw [hBM] at hB
  rw [← hB.unique hM]
  ring

/-- **(ons:field-pressure) for every real field.** For `K ≥ 0` and every real `h` (including
`h = 0` and `h < 0`): `λ ↦ log(1 - λ sech² h)` is `ν_K`-integrable and
`ψ₃(K, h) = 3K + log(2 cosh h) + ½ ∫ log(1 - λ sech² h) dν_K(λ)`. The paper states the formula
for `h > 0`; the case `h = 0` is the zero-field limit and `h < 0` follows by spin-flip
symmetry. -/
theorem exAG_field_pressure_all (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    Integrable (fun t : ℝ ↦ Real.log (1 - t / Real.cosh h ^ 2)) (exAG_nu K) ∧
    pressure (fun _ ↦ K) h = 3 * K + Real.log (2 * Real.cosh h) +
      1 / 2 * ∫ t, Real.log (1 - t / Real.cosh h ^ 2) ∂(exAG_nu K) := by
  have hpos : ∀ h : ℝ, 0 < h →
      Integrable (fun t : ℝ ↦ Real.log (1 - t / Real.cosh h ^ 2)) (exAG_nu K) ∧
      pressure (fun _ ↦ K) h = 3 * K + Real.log (2 * Real.cosh h) +
        1 / 2 * ∫ t, Real.log (1 - t / Real.cosh h ^ 2) ∂(exAG_nu K) := fun h hh ↦
    ⟨(exAG_field_pressure K hK h hh).1, (exAG_field_pressure K hK h hh).2.1⟩
  rcases lt_trichotomy h 0 with hneg | rfl | hh
  · have h1 := hpos (-h) (by linarith)
    rw [pressure_neg_field, Real.cosh_neg] at h1
    exact h1
  · simp only [Real.cosh_zero, one_pow, div_one, mul_one]
    exact ⟨(exAG_log_expansion K hK).1, exAG_zero_field K hK⟩
  · exact hpos h hh

end Ising3D
