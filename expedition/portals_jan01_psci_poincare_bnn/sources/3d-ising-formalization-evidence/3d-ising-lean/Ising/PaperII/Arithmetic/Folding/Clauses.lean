import Ising.PaperII.MagneticField.Response.Field
import Ising.PaperII.Pressure.Truncation.Asymp
import Ising.PaperII.Pressure.Uniqueness.Germ
import Ising.PaperII.Moments.Tori.Weak

/-!
# Stage P2S, part 3: short clauses of sections 6 and 7

Paper II, `sections/06-magnetic-field.tex`, lines 383-385, 426-428 and 440-447, and
`sections/07-yang-lee.tex`, lines 148-151 and 226-250; problem 3 of the audit of the main text.

* `p2S_mag_lower`: `u ≤ m(y, h) ≤ 1` for `h > 0`, `u = tanh h`.
* `p2S_kernel_integral`: the integral of the kernel over `0 < u < |tanh h|` is at most
  `log(1 + |tanh h|)`; `p2S_Kpressure_zero_field`: (eq:Kpressure) extends continuously to `h = 0`.
* `p2S_calB_asymptotic`, `p2S_calB_ordered`: `𝓑((1 - u²) ξ₀, y) ~ m_sp(y)/(2u)` as `u ↓ 0` when
  `m_sp(y) > 0`, in particular in the ordered phase; `p2S_kernel_term_tendsto`: every fixed term of
  the series of the kernel tends to zero.
* `p2S_partial_sums`: `S_n/√n → m_sp(y)/Γ(3/2) = 2 m_sp(y)/√π` with `S_n = Σ_{j=1}^n m_j(y)`.
* `p2S_same_limiting_measure`: two exact representations of the pressure at one temperature give
  the same limiting measure `ν_y`.

Dictionary: `y = e^{-4K} = exAE_y K`, `K ≥ 0`; `ξ₀ = (1 - y)/4 = exAE_d K`;
`𝓑(ξ, y) = exAG_AisoB y ξ`; `𝓚(y, u) = exAG_kernelB K u`; `m(y, h) = exAG_mag K h`;
`m_n(y) = exAE_M n K`; `m_sp(y) = spontaneousMagnetization K`; the limiting measure `ν_y` is
`exAH_nu K`.
-/

open Filter Topology MeasureTheory Polynomial Asymptotics

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The lower bound on the magnetization -/

/-- **`06`, lines 383-385** (statement C of the audit): for `h > 0`, `u ≤ m(y, h) ≤ 1`,
`u = tanh h`. -/
theorem p2S_mag_lower (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    Real.tanh h ≤ exAG_mag K h ∧ exAG_mag K h ≤ 1 := by
  refine ⟨?_, (exAG_mag_bounds K hK h hh).2⟩
  have h0 : 0 < Real.tanh h := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hh) (Real.cosh_pos h)
  have h1 : Real.tanh h < 1 := Real.tanh_lt_one h
  have hb := (exAG_kernelB_bound K hK _ h0 h1).1
  rw [exAG_kernelB_mag K hK _ h0 h1, Real.artanh_tanh] at hb
  have h2 : 0 < 1 - Real.tanh h ^ 2 := by nlinarith
  have h3 := mul_nonneg hb h2.le
  rw [div_mul_cancel₀ _ h2.ne'] at h3
  linarith

/-! ### The kernel near `u = 0` -/

/-- `∫_0^a du/(1 + u) = log(1 + a)` for `a ≥ 0`. -/
theorem p2S_integral_one_div (a : ℝ) (ha0 : 0 ≤ a) :
    IntegrableOn (fun u : ℝ ↦ 1 / (1 + u)) (Set.Ioo 0 a) ∧
      ∫ u in Set.Ioo 0 a, 1 / (1 + u) = Real.log (1 + a) := by
  have hpos : ∀ u ∈ Set.Icc 0 a, 1 + u ≠ 0 := fun u hu ↦ by
    have := hu.1
    positivity
  have h2 : Continuous fun u : ℝ ↦ 1 + u := by fun_prop
  have hcont : ContinuousOn (fun u : ℝ ↦ 1 / (1 + u)) (Set.Icc 0 a) :=
    ContinuousOn.div continuousOn_const h2.continuousOn hpos
  refine ⟨hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self, ?_⟩
  rw [← Set.uIcc_of_le ha0] at hcont hpos
  have hd : ∀ u ∈ Set.uIcc 0 a, HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + u)) u :=
    fun u hu ↦ ((hasDerivAt_id' u).const_add 1).log (hpos u hu)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha0, h1, add_zero,
    Real.log_one, sub_zero]

/-- **`06`, lines 426-427**: by (eq:Kbound) the integral of `𝓚(y, u)` over `0 < u < |tanh h|` is at
most `log(1 + |tanh h|)`; the integrand is nonnegative and integrable there. -/
theorem p2S_kernel_integral (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    IntegrableOn (exAG_kernelB K) (Set.Ioo 0 |Real.tanh h|) ∧
      0 ≤ ∫ u in Set.Ioo 0 |Real.tanh h|, exAG_kernelB K u ∧
      ∫ u in Set.Ioo 0 |Real.tanh h|, exAG_kernelB K u ≤ Real.log (1 + |Real.tanh h|) := by
  set a := |Real.tanh h| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  have ha1 : a < 1 := Real.abs_tanh_lt_one h
  have hsub : Set.Ioo 0 a ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo_right ha1.le
  have hint : IntegrableOn (exAG_kernelB K) (Set.Ioo 0 a) :=
    (exAG_regularizedB K hK).1.mono_set hsub
  have hbd : ∀ u ∈ Set.Ioo 0 a, 0 ≤ exAG_kernelB K u ∧ exAG_kernelB K u ≤ 1 / (1 + u) :=
    fun u hu ↦ by
      obtain ⟨h1, h2, -⟩ := exAG_kernelB_bound K hK u (hsub hu).1 (hsub hu).2
      exact ⟨h1, h2⟩
  obtain ⟨hint2, hlog⟩ := p2S_integral_one_div a ha0
  refine ⟨hint, setIntegral_nonneg measurableSet_Ioo fun u hu ↦ (hbd u hu).1, ?_⟩
  rw [← hlog]
  exact setIntegral_mono_on hint hint2 measurableSet_Ioo fun u hu ↦ (hbd u hu).2

/-- **`06`, lines 427-428**: "Thus (eq:Kpressure) extends continuously to `h = 0` with lower limit
zero." The integral of the kernel over `(|tanh h|, 1)` tends to the integral over `(0, 1)` as
`h → 0`, and (eq:Kpressure) holds at `h = 0` with lower limit zero. -/
theorem p2S_Kpressure_zero_field (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun h : ℝ ↦ ∫ u in Set.Ioo |Real.tanh h| 1, exAG_kernelB K u) (𝓝 0)
        (𝓝 (∫ u in Set.Ioo 0 1, exAG_kernelB K u)) ∧
      pressure (fun _ ↦ K) 0 = Real.log (2 * Real.cosh 0) - 3 / 4 * Real.log (exAE_y K) -
        ∫ u in Set.Ioo 0 1, exAG_kernelB K u := by
  have hJ : ∀ h : ℝ, ∫ u in Set.Ioo |Real.tanh h| 1, exAG_kernelB K u =
      3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h := fun h ↦ by
    have h1 := (exAP_main_J53.1 K hK h).2
    rw [exAG_kernel_eq] at h1
    linarith
  have h0 := hJ 0
  rw [Real.tanh_zero, abs_zero] at h0
  have hy : -(3 / 4 * Real.log (exAE_y K)) = 3 * K := by
    rw [exAE_y, Real.log_exp]
    ring
  refine ⟨?_, by rw [h0]; linarith⟩
  rw [h0]
  simp only [hJ]
  have hc : Continuous fun h : ℝ ↦
      3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h := by
    refine (continuous_const.add ((continuous_const.mul Real.continuous_cosh).log fun h ↦
      (mul_pos two_pos (Real.cosh_pos h)).ne')).sub (exAG_pressure_lipschitz K).continuous
  exact hc.tendsto 0

/-- **`06`, lines 440-445.** If `m_sp(y) > 0` then
`𝓑((1 - u²) ξ₀, y) ~ m_sp(y)/(2u)` as `u ↓ 0`. -/
theorem p2S_calB_asymptotic (K : ℝ) (hK : 0 ≤ K) (hm : 0 < spontaneousMagnetization K) :
    (fun u : ℝ ↦ exAG_AisoB (exAE_y K) ((1 - u ^ 2) * exAE_d K)) ~[𝓝[>] 0]
      fun u : ℝ ↦ spontaneousMagnetization K / (2 * u) := by
  have hne : ∀ᶠ u : ℝ in 𝓝[>] 0, spontaneousMagnetization K / (2 * u) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : (0 : ℝ) < u := hu
    positivity
  rw [isEquivalent_iff_tendsto_one hne]
  have h1 : Tendsto (fun u : ℝ ↦ (1 - u ^ 2) / spontaneousMagnetization K) (𝓝[>] 0)
      (𝓝 ((1 - 0 ^ 2) / spontaneousMagnetization K)) :=
    ((by fun_prop : Continuous fun u : ℝ ↦ (1 - u ^ 2) / spontaneousMagnetization K).tendsto
      0).mono_left nhdsWithin_le_nhds
  have h2 := (exAG_kernelB_tendsto_zero K hK).mul h1
  have h3 : spontaneousMagnetization K * ((1 - 0 ^ 2) / spontaneousMagnetization K) = 1 := by
    field_simp
    norm_num
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
  have hu0 := hu.1.ne'
  have hu2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
  rw [Pi.div_apply, exAG_kernelB, mul_comm (1 - u ^ 2) (exAE_d K)]
  field_simp

/-- **`06`, lines 440-445, in the ordered phase**, `K > K_c = criticalCoupling`: there
`m_sp(y) > 0` and `𝓑((1 - u²) ξ₀, y) ~ m_sp(y)/(2u)` as `u ↓ 0`. -/
theorem p2S_calB_ordered (K : ℝ) (hK : criticalCoupling < K) :
    0 < spontaneousMagnetization K ∧
      (fun u : ℝ ↦ exAG_AisoB (exAE_y K) ((1 - u ^ 2) * exAE_d K)) ~[𝓝[>] 0]
        fun u : ℝ ↦ spontaneousMagnetization K / (2 * u) := by
  have h1 := spontaneousMagnetization_pos_of_criticalCoupling_lt hK
  exact ⟨h1, p2S_calB_asymptotic K (criticalCoupling_pos.le.trans hK.le) h1⟩

/-- **`06`, lines 446-448**: every fixed term `u m_n(y) (1 - u²)^{n-1}` of the series of the kernel
(eq:regularized-kernel) tends to zero as `u ↓ 0`, while the sum over all orders tends to
`m_sp(y)`. -/
theorem p2S_kernel_term_tendsto (K : ℝ) (hK : 0 ≤ K) :
    (∀ n : ℕ, 1 ≤ n →
      Tendsto (fun u : ℝ ↦ u * (exAE_M n K * (1 - u ^ 2) ^ (n - 1))) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ u : ℝ, 0 < u → u < 1 →
        HasSum (fun n : ℕ ↦ u * (exAE_M (n + 1) K * (1 - u ^ 2) ^ n)) (exAG_kernelB K u)) ∧
      Tendsto (exAG_kernelB K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) := by
  refine ⟨fun n _ ↦ ?_, fun u hu0 hu1 ↦ ?_, exAG_kernelB_tendsto_zero K hK⟩
  · have hc : Continuous fun u : ℝ ↦ u * (exAE_M n K * (1 - u ^ 2) ^ (n - 1)) := by fun_prop
    have h := hc.tendsto 0
    rw [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have hx0 : 0 < 1 - u ^ 2 := by nlinarith
    have hx1 : 1 - u ^ 2 < 1 := by nlinarith
    have h := (exAG_resolventB K hK (1 - u ^ 2) hx0.le hx1).2.1.mul_left (2 * u / (1 - u ^ 2))
    refine h.congr_fun fun n ↦ ?_
    field_simp
    ring

/-! ### The partial sums of the moments -/

/-- **`07`, lines 226-250.** With `S_n = Σ_{j=1}^n m_j(y)`, for every `0 < y ≤ 1` (the case
`m_sp(y) = 0` included):
`√(1 - w) Σ_{j ≥ 1} m_j(y) w^j → m_sp(y)` as `w ↑ 1`, and
`S_n/√n → m_sp(y)/Γ(3/2) = 2 m_sp(y)/√π`. -/
theorem p2S_partial_sums (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun w : ℝ ↦ Real.sqrt (1 - w) * ∑' j : ℕ, exAE_M (j + 1) K * w ^ (j + 1)) (𝓝[<] 1)
        (𝓝 (spontaneousMagnetization K)) ∧
      Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.Icc 1 n, exAE_M j K) / Real.sqrt n) atTop
        (𝓝 (spontaneousMagnetization K / Real.Gamma (3 / 2))) ∧
      spontaneousMagnetization K / Real.Gamma (3 / 2) =
        2 * spontaneousMagnetization K / Real.sqrt Real.pi := by
  have hG : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hker := p2S_kernel_term_tendsto K hK
  -- the function of `w = 1 - u²` is `(1 - u²)` times the kernel
  have hf : ∀ w : ℝ, 0 < w → w < 1 →
      HasSum (fun j : ℕ ↦ exAE_M (j + 1) K * w ^ (j + 1))
        (w * exAG_kernelB K (Real.sqrt (1 - w)) / Real.sqrt (1 - w)) := by
    intro w hw0 hw1
    have hs : 0 < Real.sqrt (1 - w) := Real.sqrt_pos.2 (by linarith)
    have hs1 : Real.sqrt (1 - w) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      linarith
    have hsq : 1 - Real.sqrt (1 - w) ^ 2 = w := by
      rw [Real.sq_sqrt (by linarith)]
      ring
    have h := (hker.2.1 _ hs hs1).mul_left (w / Real.sqrt (1 - w))
    rw [hsq] at h
    rw [show w * exAG_kernelB K (Real.sqrt (1 - w)) / Real.sqrt (1 - w) =
      w / Real.sqrt (1 - w) * exAG_kernelB K (Real.sqrt (1 - w)) by ring]
    refine h.congr_fun fun j ↦ ?_
    rw [pow_succ]
    field_simp
  have hsqrt : Tendsto (fun w : ℝ ↦ Real.sqrt (1 - w)) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (by fun_prop : Continuous fun w : ℝ ↦ Real.sqrt (1 - w)).tendsto 1
      rw [sub_self, Real.sqrt_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact Real.sqrt_pos.2 (sub_pos.2 hw)
  have hid : Tendsto (fun w : ℝ ↦ w) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun w : ℝ ↦ w * exAG_kernelB K (Real.sqrt (1 - w))) (𝓝[<] 1)
      (𝓝 (spontaneousMagnetization K)) := by
    have h := hid.mul (hker.2.2.comp hsqrt)
    rwa [one_mul] at h
  have hI : ∀ᶠ w : ℝ in 𝓝[<] 1, w ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)
  have hA : Tendsto (fun w : ℝ ↦ Real.sqrt (1 - w) * ∑' j : ℕ, exAE_M (j + 1) K * w ^ (j + 1))
      (𝓝[<] 1) (𝓝 (spontaneousMagnetization K)) := by
    refine hlim.congr' ?_
    filter_upwards [hI] with w hw
    have hs : 0 < Real.sqrt (1 - w) := Real.sqrt_pos.2 (by linarith [hw.2])
    rw [(hf w hw.1 hw.2).tsum_eq]
    field_simp
  refine ⟨hA, ?_, by rw [hG]; field_simp⟩
  have hkar := exAC_J114_karamata (fun n ↦ if n = 0 then 0 else exAE_M n K)
    (fun w ↦ ∑' j : ℕ, exAE_M (j + 1) K * w ^ (j + 1)) (1 / 2) (spontaneousMagnetization K)
    (fun n ↦ by
      split_ifs
      · exact le_rfl
      · exact exAP_M_nonneg K hK n) (by norm_num) (fun x hx ↦ by
      have h := (hasSum_nat_add_iff
        (f := fun n : ℕ ↦ (if n = 0 then 0 else exAE_M n K) * x ^ n) 1).1
        (by
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          exact (hf x hx.1 hx.2).summable.hasSum)
      simpa using h) (hA.congr' (by
      filter_upwards with w
      rw [Real.sqrt_eq_rpow]))
  rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hkar
  refine hkar.congr fun n ↦ ?_
  have hsum : ∑ k ∈ Finset.range (n + 1), (if k = 0 then 0 else exAE_M k K) =
      ∑ j ∈ Finset.Icc 1 n, exAE_M j K := by
    rw [Finset.sum_range_succ', ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  rw [hsum, Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow]
  ring

/-! ### The limiting measure of an exact representation -/

/-- The existence part of `07`, lines 145-151: for every exact representation `F` the limiting
measure `ν_y` (the weak limit of the torus measures, `exAH_nu_tendsto`) is a probability measure
on `[0, 1]` with the moments `2 ξ₀^n B_n(y)` read off from `F`. -/
theorem p2S_limiting_measure_of_rep {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {F : ℂ → ℂ}
    (hF : p2D_IsRep y F) :
    IsProbabilityMeasure (exAH_nu (p2D_K y)) ∧ exAH_nu (p2D_K y) (Set.Icc 0 1)ᶜ = 0 ∧
      ∀ n : ℕ, 1 ≤ n → ((∫ l, l ^ n ∂(exAH_nu (p2D_K y)) : ℝ) : ℂ) =
        2 * (((1 - y) / 4 : ℝ) : ℂ) ^ n *
          p2D_extract (((1 - y : ℝ)) : ℂ) (p2D_taylor F) n := by
  obtain ⟨hK, hKy, -⟩ := p2D_K_spec hy0 hy1.le
  refine ⟨exAH_nu_isProbabilityMeasure _ hK, exAH_nu_support _, fun n hn ↦ ?_⟩
  rw [exAH_nu_moment_C _ hK n hn, hKy, p2D_universal_rows_rep hy0 hy1 hF n hn,
    p2D_C_eval y n hn]
  push_cast
  rw [div_pow]
  ring

/-- **`07`, lines 145-151.** Fix `0 < y < 1`. An exact representation `F` of the field-dependent
pressure at this temperature (stage D's `p2D_IsRep y F`) gives the numbers
`B_n(y) = n [ξ^n]{log(1 + t_y(ξ)) - F(t_y(ξ))}` (`p2D_extract`, (eq:universal-rows)) and the moments
`m_n(y) = 2 ξ₀^n B_n(y)`. There is exactly one probability measure on `[0, 1]` with these moments,
it is the limiting measure `ν_y`, and two exact representations give the same limiting
measure. -/
theorem p2S_same_limiting_measure {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) {F₁ F₂ : ℂ → ℂ}
    (hF₁ : p2D_IsRep y F₁) (hF₂ : p2D_IsRep y F₂) (ν₁ ν₂ : Measure ℝ)
    (hν₁ : IsProbabilityMeasure ν₁) (hν₂ : IsProbabilityMeasure ν₂)
    (hs₁ : ν₁ (Set.Icc 0 1)ᶜ = 0) (hs₂ : ν₂ (Set.Icc 0 1)ᶜ = 0)
    (hm₁ : ∀ n : ℕ, 1 ≤ n → ((∫ l, l ^ n ∂ν₁ : ℝ) : ℂ) =
      2 * (((1 - y) / 4 : ℝ) : ℂ) ^ n *
        p2D_extract (((1 - y : ℝ)) : ℂ) (p2D_taylor F₁) n)
    (hm₂ : ∀ n : ℕ, 1 ≤ n → ((∫ l, l ^ n ∂ν₂ : ℝ) : ℂ) =
      2 * (((1 - y) / 4 : ℝ) : ℂ) ^ n *
        p2D_extract (((1 - y : ℝ)) : ℂ) (p2D_taylor F₂) n) :
    ν₁ = ν₂ ∧ ν₁ = exAH_nu (p2D_K y) := by
  have hK := p2D_K_spec hy0 hy1.le
  have hm := p2S_limiting_measure_of_rep hy0 hy1 hF₁
  have hP := hm.1
  have hrep : ∀ n : ℕ, 1 ≤ n → p2D_extract (((1 - y : ℝ)) : ℂ) (p2D_taylor F₂) n =
      p2D_extract (((1 - y : ℝ)) : ℂ) (p2D_taylor F₁) n := fun n hn ↦ by
    rw [p2D_universal_rows_rep hy0 hy1 hF₁ n hn, p2D_universal_rows_rep hy0 hy1 hF₂ n hn]
  have e₁ : ν₁ = exAH_nu (p2D_K y) := exAB_determinacy _ _ hs₁ hm.2.1 fun n hn ↦
    Complex.ofReal_injective ((hm₁ n hn).trans (hm.2.2 n hn).symm)
  have e₂ : ν₂ = exAH_nu (p2D_K y) := exAB_determinacy _ _ hs₂ hm.2.1 fun n hn ↦
    Complex.ofReal_injective ((hm₂ n hn).trans (by rw [hrep n hn]; exact (hm.2.2 n hn).symm))
  exact ⟨e₁.trans e₂.symm, e₁⟩

end

end Ising3D
