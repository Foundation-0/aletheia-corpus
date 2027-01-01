import Ising.PaperII.Moments.Thermodynamics.Tail
import Ising.PaperII.Moments.Measures.RegKernel

/-!
# Stage ExAG: the arithmetic kernel and the regularized kernel in `B_n` form

Tex 675-685 of `cubic_ising_onsager.tex` (inventory entries J50, J51 and the kernel clauses of
J39), with the series `Σ_{n ≥ 1} ξ^n B_n(y)` (`exAG_AisoB`) in place of the arithmetic kernel and
`exAG_kernelB` in place of the regularized kernel. For `K ≥ 0`, `y = e^{-4K}`, `d = d(K)`:

* `exAG_AisoB_eq`, `exAG_kernelB_eq`: the two kernels are the generic kernels of stage ExAB for
  the measure `ν_K`;
* `exAG_resolventB`: (ons:kernel-resolvent), `A(y, d x) = ½ Σ M_n x^n = ½ ∫ λx/(1 - λx) dν_K`
  for `0 ≤ x < 1`;
* `exAG_kernelB_resolvent`, `exAG_kernelB_mag`: (ons:mag-kernel-identity),
  `𝒦(K, u) = u ∫ λ/(1 - λ(1 - u²)) dν_K = (m(K, artanh u) - u)/(1 - u²)` for `0 < u < 1`;
* `exAG_kernelB_bound`: (ons:kernel-bound), `0 ≤ 𝒦(K, u) ≤ 1/(1 + u) ≤ 1`;
* `exAG_kernelB_tendsto_zero`, `exAG_kernelB_tendsto_one`, `exAG_kernelB_continuousOn`,
  `exAG_kernelB_extension`: the kernel is continuous on `(0,1)` and extends continuously to
  `[0,1]` with the values `m_+(K)` at `0` (ons:magnetization) and `M_1(K)` at `1`;
* `exAG_integralB`, `exAG_regularizedB`: (ons:integral) with its improper reading and
  (ons:regularized).
-/

open Filter Topology MeasureTheory Polynomial

set_option autoImplicit false

namespace Ising3D

/-- For `K ≥ 0` and every real `x`: `Σ_{n ≥ 1} (d x)^n B_n(y) = ½ Σ_{n ≥ 1} M_n(K) x^n`, i.e. the
arithmetic kernel in `B_n` form at `ξ = d(K) x` is the generic moment kernel of `ν_K` (termwise
identity of the two series; no convergence is needed). -/
theorem exAG_AisoB_eq (K : ℝ) (hK : 0 ≤ K) (x : ℝ) :
    exAG_AisoB (exAE_y K) (exAE_d K * x) = exAB_kernel (exAG_nu K) x := by
  unfold exAG_AisoB exAB_kernel
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [exAG_moment_eq K hK, exAG_M_eq K (n + 1) (by omega)]
  ring

/-- For `K ≥ 0` the regularized kernel in `B_n` form is the generic regularized kernel of
`ν_K`. -/
theorem exAG_kernelB_eq (K : ℝ) (hK : 0 ≤ K) (u : ℝ) :
    exAG_kernelB K u = exAB_regKernel (exAG_nu K) u := by
  unfold exAG_kernelB exAB_regKernel
  rw [exAG_AisoB_eq K hK]

/-- **(ons:kernel-resolvent) in `B_n` form, tex 676-679.** For `K ≥ 0` and `0 ≤ x < 1`:
`Σ_{n ≥ 1} (d x)^n B_n(y) = ½ Σ_{n ≥ 1} M_n(K) x^n = ½ ∫ λx/(1 - λx) dν_K(λ)`; both series
converge and the integrand is `ν_K`-integrable. -/
theorem exAG_resolventB (K : ℝ) (hK : 0 ≤ K) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ (exAE_d K * x) ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)))
      (exAG_AisoB (exAE_y K) (exAE_d K * x)) ∧
    HasSum (fun n : ℕ ↦ 1 / 2 * (exAE_M (n + 1) K * x ^ (n + 1)))
      (exAG_AisoB (exAE_y K) (exAE_d K * x)) ∧
    Integrable (fun t : ℝ ↦ t * x / (1 - t * x)) (exAG_nu K) ∧
    exAG_AisoB (exAE_y K) (exAE_d K * x) =
      1 / 2 * ∫ t, t * x / (1 - t * x) ∂(exAG_nu K) := by
  obtain ⟨h1, h2⟩ := exAB_kernel_resolvent (exAG_nu K) (exAG_nu_support K) x hx0 hx1
  rw [← exAG_AisoB_eq K hK] at h1 h2
  simp only [exAG_moment_eq K hK] at h1
  refine ⟨?_, h1, (exAB_resolvent (exAG_nu K) (exAG_nu_support K) x hx0 hx1).1, h2⟩
  convert h1 using 1
  funext n
  rw [exAG_M_eq K (n + 1) (by omega)]
  ring

/-- **(ons:mag-kernel-identity), first expression, in `B_n` form (tex 681-683).** For `K ≥ 0`
and `0 < u < 1`: `λ ↦ λ/(1 - λ(1 - u²))` is `ν_K`-integrable and
`𝒦(K, u) = u ∫ λ/(1 - λ(1 - u²)) dν_K(λ)`. -/
theorem exAG_kernelB_resolvent (K : ℝ) (hK : 0 ≤ K) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    Integrable (fun t : ℝ ↦ t / (1 - t * (1 - u ^ 2))) (exAG_nu K) ∧
    exAG_kernelB K u = u * ∫ t, t / (1 - t * (1 - u ^ 2)) ∂(exAG_nu K) := by
  obtain ⟨hx0, hx1⟩ := exAB_one_sub_sq_mem u hu0 hu1
  refine ⟨(exAG_log_integral_hasDerivAt (exAG_nu K) (exAG_nu_support K) _ hx0.le hx1).1, ?_⟩
  rw [exAG_kernelB_eq K hK]
  exact exAB_regKernel_resolvent (exAG_nu K) (exAG_nu_support K) u hu0 hu1

/-- **(ons:mag-kernel-identity), second expression, in `B_n` form (tex 681-683).** For `K ≥ 0`
and `0 < u < 1`: `𝒦(K, u) = (m(K, artanh u) - u)/(1 - u²)`. -/
theorem exAG_kernelB_mag (K : ℝ) (hK : 0 ≤ K) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    exAG_kernelB K u = (exAG_mag K (Real.artanh u) - u) / (1 - u ^ 2) := by
  obtain ⟨hx0, hx1⟩ := exAB_one_sub_sq_mem u hu0 hu1
  have hh : 0 < Real.artanh u := Real.artanh_pos ⟨hu0, hu1⟩
  have hth : Real.tanh (Real.artanh u) = u := Real.tanh_artanh ⟨by linarith, hu1⟩
  obtain ⟨-, hmag⟩ := exAG_mag_formula K hK _ hh
  rw [hth] at hmag
  obtain ⟨hint, hker⟩ := exAG_kernelB_resolvent K hK u hu0 hu1
  have hsplit : ∫ t, 1 / (1 - t * (1 - u ^ 2)) ∂(exAG_nu K) =
      1 + (1 - u ^ 2) * ∫ t, t / (1 - t * (1 - u ^ 2)) ∂(exAG_nu K) := by
    have h1 : ∫ t, 1 / (1 - t * (1 - u ^ 2)) ∂(exAG_nu K) =
        ∫ t, (1 + (1 - u ^ 2) * (t / (1 - t * (1 - u ^ 2)))) ∂(exAG_nu K) := by
      refine integral_congr_ae ?_
      filter_upwards [exAB_ae_mem (exAG_nu K) (exAG_nu_support K)] with t ht
      have hpos : 0 < 1 - t * (1 - u ^ 2) := by nlinarith [ht.1, ht.2]
      field_simp
      ring
    rw [h1, integral_add (integrable_const 1) (hint.const_mul _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  rw [hmag, hsplit, hker, eq_div_iff hx0.ne']
  ring

/-- **(ons:kernel-bound) in `B_n` form, tex 605-607.** For `K ≥ 0` and `0 < u < 1`:
`0 ≤ 𝒦(K, u) ≤ 1/(1 + u) ≤ 1`. -/
theorem exAG_kernelB_bound (K : ℝ) (hK : 0 ≤ K) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    0 ≤ exAG_kernelB K u ∧ exAG_kernelB K u ≤ 1 / (1 + u) ∧ 1 / (1 + u) ≤ 1 := by
  obtain ⟨hx0, -⟩ := exAB_one_sub_sq_mem u hu0 hu1
  refine ⟨?_, ?_, ?_⟩
  · rw [exAG_kernelB_eq K hK]
    exact exAB_regKernel_nonneg (exAG_nu K) (exAG_nu_support K) u hu0.le hu1.le
  · rw [exAG_kernelB_mag K hK u hu0 hu1, div_le_div_iff₀ hx0 (by linarith)]
    have hm := (exAG_mag_bounds K hK _ (Real.artanh_pos ⟨hu0, hu1⟩)).2
    nlinarith [mul_nonneg hu0.le (sub_nonneg.2 hm)]
  · rw [div_le_one (by linarith)]
    linarith

/-- For a probability measure `ν` carried by `[0,1]`, the function
`u ↦ ∫ t/(1 - t(1 - u²)) dν(t)` is continuous at every `u₀ > 0` (dominated convergence: the
integrand is bounded by `1/min(1, u²)`). -/
theorem exAG_resolvent_continuousAt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (u₀ : ℝ) (hu₀ : 0 < u₀) :
    ContinuousAt (fun u : ℝ ↦ ∫ t, t / (1 - t * (1 - u ^ 2)) ∂ν) u₀ := by
  have hc : 0 < min 1 ((u₀ / 2) ^ 2) := lt_min one_pos (by positivity)
  have hden : ∀ u : ℝ, u₀ / 2 < u → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      min 1 ((u₀ / 2) ^ 2) ≤ 1 - t * (1 - u ^ 2) := by
    intro u hu t ht
    have h1 : min 1 ((u₀ / 2) ^ 2) ≤ 1 := min_le_left _ _
    have h2 : min 1 ((u₀ / 2) ^ 2) ≤ u ^ 2 :=
      (min_le_right _ _).trans (pow_le_pow_left₀ (by positivity) hu.le 2)
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h1),
      mul_nonneg ht.1 (sub_nonneg.2 h2)]
  refine continuousAt_of_dominated (bound := fun _ ↦ 1 / min 1 ((u₀ / 2) ^ 2)) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun u ↦
      (measurable_id.div (measurable_const.sub (measurable_id.mul_const _))).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (show u₀ / 2 < u₀ by linarith)] with u hu
    filter_upwards [exAB_ae_mem ν hν] with t ht
    have hD := hden u hu t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht.1 (hc.le.trans hD))]
    exact div_le_div₀ zero_le_one ht.2 hc hD
  · filter_upwards [exAB_ae_mem ν hν] with t ht
    have hD := hden u₀ (by linarith) t ht
    exact continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul
      (continuousAt_const.sub (continuousAt_id.pow 2)))) (ne_of_gt (hc.trans_le hD))

/-- **The regularized kernel is continuous on `(0,1)`** (`B_n` form; `K ≥ 0`). -/
theorem exAG_kernelB_continuousOn (K : ℝ) (hK : 0 ≤ K) :
    ContinuousOn (exAG_kernelB K) (Set.Ioo 0 1) := by
  have hg : ContinuousOn
      (fun u : ℝ ↦ u * ∫ t, t / (1 - t * (1 - u ^ 2)) ∂(exAG_nu K)) (Set.Ioo 0 1) :=
    fun u hu ↦ (continuousAt_id.mul (exAG_resolvent_continuousAt (exAG_nu K)
      (exAG_nu_support K) u hu.1)).continuousWithinAt
  exact hg.congr fun u hu ↦ (exAG_kernelB_resolvent K hK u hu.1 hu.2).2

/-- **The upper endpoint: `𝒦(K, u) → M_1(K)` as `u ↑ 1`** (`B_n` form, tex 684: "dominated
convergence in the first expression gives `𝒦(K, 1) = M_1(K)`"). -/
theorem exAG_kernelB_tendsto_one (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (exAG_kernelB K) (𝓝[<] 1) (𝓝 (exAE_M 1 K)) := by
  have hc : ContinuousAt
      (fun u : ℝ ↦ u * ∫ t, t / (1 - t * (1 - u ^ 2)) ∂(exAG_nu K)) 1 :=
    continuousAt_id.mul (exAG_resolvent_continuousAt (exAG_nu K) (exAG_nu_support K) 1 one_pos)
  have hval : (1 : ℝ) * ∫ t, t / (1 - t * (1 - (1 : ℝ) ^ 2)) ∂(exAG_nu K) = exAE_M 1 K := by
    have h1 := exAG_nu_moment K hK 1
    simp only [pow_one] at h1
    simp only [one_pow, sub_self, mul_zero, sub_zero, div_one, one_mul]
    exact h1
  have ht : Tendsto (fun u : ℝ ↦ u * ∫ t, t / (1 - t * (1 - u ^ 2)) ∂(exAG_nu K)) (𝓝 1)
      (𝓝 ((1 : ℝ) * ∫ t, t / (1 - t * (1 - (1 : ℝ) ^ 2)) ∂(exAG_nu K))) := hc.tendsto
  rw [hval] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with u hu
  exact (exAG_kernelB_resolvent K hK u hu.1 hu.2).2.symm

/-- As `u ↓ 0`, `artanh u ↓ 0`. -/
theorem exAG_artanh_tendsto : Tendsto Real.artanh (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : ContinuousAt (fun x : ℝ ↦ Real.log (Real.sqrt ((1 + x) / (1 - x)))) 0 := by
      refine ContinuousAt.log (Real.continuous_sqrt.continuousAt.comp ?_) (by
        rw [add_zero, sub_zero, div_one, Real.sqrt_one]
        exact one_ne_zero)
      exact (continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) (by
          change (1 : ℝ) - 0 ≠ 0
          rw [sub_zero]
          exact one_ne_zero)
    have ht : Tendsto Real.artanh (𝓝 0) (𝓝 (Real.artanh 0)) := hc.tendsto
    rw [Real.artanh_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with u hu
    exact Real.artanh_pos hu

/-- **The lower endpoint (ons:magnetization): `𝒦(K, u) → m_+(K)` as `u ↓ 0`** (`B_n` form, tex
609-611 and 684). The lower endpoint of the kernel carries the spontaneous magnetization. -/
theorem exAG_kernelB_tendsto_zero (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (exAG_kernelB K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) := by
  have hm := (exAG_mag_tendsto K hK).comp exAG_artanh_tendsto
  have hid : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun u : ℝ ↦ 1 - u ^ 2) (𝓝[>] 0) (𝓝 (1 - (0 : ℝ) ^ 2)) :=
    tendsto_const_nhds.sub (hid.pow 2)
  have h := (hm.sub hid).div hden (by norm_num)
  have e : (spontaneousMagnetization K - 0) / (1 - (0 : ℝ) ^ 2) =
      spontaneousMagnetization K := by
    norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with u hu
  exact (exAG_kernelB_mag K hK u hu.1 hu.2).symm

/-- **Continuous extension of the kernel to `[0,1]`** (`B_n` form; tex 604, 609-611, 684-685).
For `K ≥ 0` there is a function continuous on `[0,1]` that coincides with `𝒦(K, ·)` on `(0,1)`,
with the value `m_+(K)` at `0` and `M_1(K)` at `1`. -/
theorem exAG_kernelB_extension (K : ℝ) (hK : 0 ≤ K) :
    ∃ Kc : ℝ → ℝ, ContinuousOn Kc (Set.Icc 0 1) ∧
      Set.EqOn Kc (exAG_kernelB K) (Set.Ioo 0 1) ∧
      Kc 0 = spontaneousMagnetization K ∧ Kc 1 = exAE_M 1 K :=
  ⟨extendFrom (Set.Ioo 0 1) (exAG_kernelB K),
    continuousOn_Icc_extendFrom_Ioo (exAG_kernelB_continuousOn K hK)
      (exAG_kernelB_tendsto_zero K hK) (exAG_kernelB_tendsto_one K hK),
    fun u hu ↦ extendFrom_extends (exAG_kernelB_continuousOn K hK) u hu,
    eq_lim_at_left_extendFrom_Ioo zero_lt_one (exAG_kernelB_tendsto_zero K hK),
    eq_lim_at_right_extendFrom_Ioo zero_lt_one (exAG_kernelB_tendsto_one K hK)⟩

/-- The value of the series: `½ Σ_{n ≥ 1} M_n(K)/n = 3K + log 2 - ψ₃(K)` (as a `tsum` of the
generic moments of `ν_K`; the series converges by `exAG_summable_M`). -/
theorem exAG_half_tsum (K : ℝ) (hK : 0 ≤ K) :
    1 / 2 * ∑' n : ℕ, exAB_moment (exAG_nu K) (n + 1) / (n + 1) =
      3 * K + Real.log 2 - isoPressure K := by
  rw [← tsum_mul_left]
  simpa only [exAG_moment_eq K hK] using (exAG_series_M K hK).tsum_eq

/-- **(ons:integral) in `B_n` form, tex 594-596 and 680.** For `K ≥ 0`, with `y = e^{-4K}` and
`d = d(K)`: the function `x ↦ A(y, d x)/x` is integrable on `(0,1)`,
`∫_0^1 A(y, d x) dx/x = 3K + log 2 - ψ₃(K)`, and the same value is the improper integral
`lim_{b ↑ 1} ∫_0^b`. -/
theorem exAG_integralB (K : ℝ) (hK : 0 ≤ K) :
    IntegrableOn (fun x : ℝ ↦ exAG_AisoB (exAE_y K) (exAE_d K * x) / x) (Set.Ioo 0 1) ∧
    ∫ x in Set.Ioo (0 : ℝ) 1, exAG_AisoB (exAE_y K) (exAE_d K * x) / x =
      3 * K + Real.log 2 - isoPressure K ∧
    Tendsto (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, exAG_AisoB (exAE_y K) (exAE_d K * x) / x)
      (𝓝[<] 1) (𝓝 (3 * K + Real.log 2 - isoPressure K)) := by
  have hs := exAB_summable_moment_div (exAG_nu K) (exAG_nu_support K) (exAG_tail K hK)
  have h := exAB_kernel_integral_improper (exAG_nu K) (exAG_nu_support K) hs
  have hf : (fun x : ℝ ↦ exAG_AisoB (exAE_y K) (exAE_d K * x) / x) =
      fun x : ℝ ↦ exAB_kernel (exAG_nu K) x / x := by
    funext x
    rw [exAG_AisoB_eq K hK]
  rw [hf, ← exAG_half_tsum K hK]
  exact h

/-- **(ons:regularized) in `B_n` form, tex 598-600.** For `K ≥ 0` the kernel `𝒦(K, ·)` is
integrable on `(0,1)` and `∫_0^1 𝒦(K, u) du = 3K + log 2 - ψ₃(K)`. -/
theorem exAG_regularizedB (K : ℝ) (hK : 0 ≤ K) :
    IntegrableOn (exAG_kernelB K) (Set.Ioo 0 1) ∧
    ∫ u in Set.Ioo (0 : ℝ) 1, exAG_kernelB K u = 3 * K + Real.log 2 - isoPressure K := by
  have hs := exAB_summable_moment_div (exAG_nu K) (exAG_nu_support K) (exAG_tail K hK)
  have hS : Summable fun n : ℕ ↦
      exAB_moment (exAG_nu K) (n + 1) * (1 - (0 : ℝ) ^ 2) ^ (n + 1) / (n + 1) := by
    simpa using hs
  obtain ⟨h1, h2⟩ := exAB_regKernel_integral (exAG_nu K) (exAG_nu_support K) 0 le_rfl
    zero_le_one hS
  have hf : exAG_kernelB K = exAB_regKernel (exAG_nu K) := funext (exAG_kernelB_eq K hK)
  rw [hf]
  refine ⟨h1, ?_⟩
  have h3 : HasSum (fun n : ℕ ↦ 1 / 2 * (exAE_M (n + 1) K / (n + 1)))
      (∫ u in Set.Ioo (0 : ℝ) 1, exAB_regKernel (exAG_nu K) u) := by
    simpa [exAG_moment_eq K hK] using h2
  exact h3.unique (exAG_series_M K hK)

end Ising3D
