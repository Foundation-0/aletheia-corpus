import Ising.PaperII.MagneticField.Correlations.Global
import Ising.PaperII.Moments.Asymptotics.Main
import Ising.Shared.Criticality.MeanField.Main
import Ising.Shared.Criticality.Peierls.Critical

/-!
# Stage ExAP: magnetic response and spontaneous symmetry breaking

Tex 745-758 and 3987-3991 of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` (inventory entries J57,
J58 (the identity), J60, J61, J114, J115). Throughout `K ≥ 0`, `x = sech² h = 1/cosh² h`,
`m(K, h) = exAG_mag K h = ∂_h ψ₃(K, h)`, `m_+(K) = spontaneousMagnetization K` (the paper's
`m_*(K)`), `M_n(K) = exAE_M n K`.

* `exAP_magnetization`: (field:magnetization), `m(K, h) = tanh h (1 + Σ_{n ≥ 1} M_n(K) x^n)` for
  `h > 0`, with the summability and as the derivative of the pressure;
* `exAP_term_hasDerivAt`, `exAP_term_majorant`, `exAP_termwise`: termwise differentiation of
  (field:global-series) at `h > 0` and its geometric majorant (tex 3987);
* `exAP_susceptibility_tendsto`: `m(K, h)/h → 1 + Σ_{n ≥ 1} M_n(K)` in `[0, ∞]` as `h ↓ 0`
  (monotone convergence), the zero-field susceptibility of tex 750;
  `exAP_susceptibility_tendsto_real`, `exAP_spontaneous_zero_of_summable`: the finite case;
* `exAP_spontaneous`: (field:spontaneous),
  `m_*(K) = lim_{h ↓ 0} m(K, h) = lim_n √(π n) M_n(K)`;
* `exAP_tauberian`: the steps of the Tauberian proof (tex 3987);
* `exAP_critical_isotherm`: the conditional critical-isotherm law (tex 3987-3991);
* `exAP_not_differentiable`, `exAP_not_analytic`, `exAP_one_sided_derivatives`: for
  `K > K_c` the pressure is not differentiable (hence not analytic) in `h` at `h = 0`.
-/

open Filter Topology MeasureTheory Polynomial

open scoped ENNReal

set_option autoImplicit false

namespace Ising3D

/-- `tanh h > 0` for `h > 0`. -/
theorem exAP_tanh_pos (h : ℝ) (hh : 0 < h) : 0 < Real.tanh h := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hh) (Real.cosh_pos h)

/-! ### The magnetization -/

/-- For `K ≥ 0` and `h > 0`: `Σ_{n ≥ 1} M_n(K) (sech² h)^n = m(K, h)/tanh h - 1`, a convergent
series (from (ons:field-mag) and the resolvent expansion). -/
theorem exAP_mag_hasSum (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    HasSum (fun n : ℕ ↦ exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1))
      (exAG_mag K h / Real.tanh h - 1) := by
  have hx := exAG_one_div_cosh_sq_mem h hh.ne'
  have hν := exAG_nu_support K
  have h1 := (exAB_resolvent (exAG_nu K) hν _ hx.1.le hx.2).2
  have h2 := (exAG_fl_resolvent_integral (exAG_nu K) hν _ hx.1.le hx.2).2
  have h3 := (exAG_mag_formula K hK h hh).2
  rw [← exAG_one_div_cosh_sq] at h3
  have ht : 0 < Real.tanh h := exAP_tanh_pos h hh
  have e : ∫ t, t * (1 / Real.cosh h ^ 2) / (1 - t * (1 / Real.cosh h ^ 2)) ∂(exAG_nu K) =
      1 / Real.cosh h ^ 2 * ∫ t, t / (1 - t * (1 / Real.cosh h ^ 2)) ∂(exAG_nu K) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only
    ring
  simp only [exAG_moment_eq K hK] at h1
  convert h1 using 1
  rw [h3, h2, e, mul_div_cancel_left₀ _ ht.ne']
  ring

/-- **(field:magnetization), tex 746-748 (inventory entry J57).** For `K ≥ 0` and `h > 0`, with
`x = sech² h`: the series `Σ_{n ≥ 1} M_n(K) x^n` converges, the pressure is differentiable in
the field at `h` and
`m(K, h) = ∂_h ψ₃(K, h) = tanh h (1 + Σ_{n ≥ 1} M_n(K) x^n)`. -/
theorem exAP_magnetization (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    (Summable fun n : ℕ ↦ exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1)) ∧
    exAG_mag K h = Real.tanh h *
      (1 + ∑' n : ℕ, exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1)) ∧
    HasDerivAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (Real.tanh h *
      (1 + ∑' n : ℕ, exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1))) h := by
  have h1 := exAP_mag_hasSum K hK h hh
  have ht : 0 < Real.tanh h := exAP_tanh_pos h hh
  have e : exAG_mag K h = Real.tanh h *
      (1 + ∑' n : ℕ, exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1)) := by
    rw [h1.tsum_eq]
    field_simp
    ring
  refine ⟨h1.summable, e, ?_⟩
  rw [← e]
  exact exAG_mag_hasDerivAt K hK h hh

/-! ### Termwise differentiation -/

/-- **Termwise differentiation, the terms (tex 3987).** For every real `K`, `h` and `n ≥ 1`
(written `n + 1`), the `n`-th term `(B_n(y)/n) (d sech² h)^n` of (field:global-series) has
derivative `-tanh h · M_n(K) (sech² h)^n` in `h`. -/
theorem exAP_term_hasDerivAt (K : ℝ) (n : ℕ) (h : ℝ) :
    HasDerivAt (fun h : ℝ ↦ aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
        (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))
      (-(Real.tanh h * (exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1)))) h := by
  have hc : Real.cosh h ≠ 0 := (Real.cosh_pos h).ne'
  have hc2 : Real.cosh h ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have h1 : HasDerivAt (fun h : ℝ ↦ Real.cosh h ^ 2) (2 * Real.cosh h * Real.sinh h) h := by
    simpa using (Real.hasDerivAt_cosh h).fun_pow 2
  have h2 := ((hasDerivAt_const h (exAE_d K)).fun_div h1 hc2).fun_pow (n + 1)
  have h3 := h2.const_mul (aeval (exAE_y K) (exAE_B (n + 1)) / ((n : ℝ) + 1))
  convert h3 using 1
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [exAG_M_eq K (n + 1) (by omega), Real.tanh_eq_sinh_div_cosh, Nat.add_sub_cancel,
    Nat.cast_add_one, div_pow (exAE_d K), one_div_pow]
  field_simp
  ring

/-- **The geometric majorant (tex 3987).** For `K ≥ 0` and `0 ≤ x ≤ x₀`:
`|M_n(K) x^n| ≤ x₀^n`; for `x₀ < 1` the majorant `x₀^n` is summable, which justifies termwise
differentiation on compact subintervals of `x < 1`. -/
theorem exAP_term_majorant (K : ℝ) (hK : 0 ≤ K) (x₀ x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ x₀)
    (n : ℕ) :
    |exAE_M n K * x ^ n| ≤ x₀ ^ n ∧ (x₀ < 1 → Summable fun n : ℕ ↦ x₀ ^ n) := by
  refine ⟨?_, fun h1 ↦ summable_geometric_of_lt_one (hx0.trans hx) h1⟩
  have h0 := exAP_M_nonneg K hK n
  have h1 := exAP_M_le_one K hK n
  rw [abs_of_nonneg (mul_nonneg h0 (pow_nonneg hx0 n))]
  calc exAE_M n K * x ^ n ≤ 1 * x₀ ^ n :=
        mul_le_mul h1 (pow_le_pow_left₀ hx0 hx n) (pow_nonneg hx0 n) zero_le_one
    _ = x₀ ^ n := one_mul _

/-- **Termwise differentiation of (field:global-series) at `h > 0` (tex 3987, inventory entry
J114).** For `K ≥ 0` and `h > 0`: the series of the derivatives of the terms converges, with sum
`tanh h - m(K, h)`, and it is the derivative of the sum of the series:
`∂_h Σ_n (B_n(y)/n) (d sech² h)^n = -Σ_n tanh h · M_n(K) (sech² h)^n`. -/
theorem exAP_termwise (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    HasSum (fun n : ℕ ↦ -(Real.tanh h * (exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1))))
      (Real.tanh h - exAG_mag K h) ∧
    HasDerivAt (fun h : ℝ ↦ ∑' n : ℕ, aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
        (exAE_d K / Real.cosh h ^ 2) ^ (n + 1))
      (∑' n : ℕ, -(Real.tanh h * (exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1)))) h := by
  have h1 := ((exAP_mag_hasSum K hK h hh).mul_left (Real.tanh h)).neg
  have ht : 0 < Real.tanh h := exAP_tanh_pos h hh
  have e : -(Real.tanh h * (exAG_mag K h / Real.tanh h - 1)) = Real.tanh h - exAG_mag K h := by
    field_simp
    ring
  rw [e] at h1
  refine ⟨h1, ?_⟩
  rw [h1.tsum_eq]
  have hf : (fun h : ℝ ↦ ∑' n : ℕ, aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) *
      (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)) =
      fun h : ℝ ↦ 3 * K + Real.log (2 * Real.cosh h) - pressure (fun _ ↦ K) h :=
    funext fun h ↦ (exAP_global_series K hK h).tsum_eq
  rw [hf]
  have hc : 0 < Real.cosh h := Real.cosh_pos h
  have hlog : HasDerivAt (fun h : ℝ ↦ Real.log (2 * Real.cosh h)) (Real.tanh h) h := by
    have := ((Real.hasDerivAt_cosh h).const_mul 2).log (by positivity)
    convert this using 1
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  have := ((hasDerivAt_const h (3 * K)).fun_add hlog).fun_sub (exAG_mag_hasDerivAt K hK h hh)
  simpa using this

/-! ### The zero-field susceptibility -/

/-- Monotone convergence for power series with nonnegative coefficients in `[0, ∞]`: if
`x_i → 1` with `x_i ≤ 1` eventually, then `Σ_n a_n x_i^{n+1} → Σ_n a_n` (finite or not). -/
theorem exAP_tsum_pow_tendsto {α : Type*} (l : Filter α) (a : ℕ → ℝ≥0∞) (ha : ∀ n, a n ≠ ⊤)
    (x : α → ℝ≥0∞) (hx : Tendsto x l (𝓝 1)) (hx1 : ∀ᶠ i in l, x i ≤ 1) :
    Tendsto (fun i ↦ ∑' n : ℕ, a n * x i ^ (n + 1)) l (𝓝 (∑' n : ℕ, a n)) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [tsum_eq_iSup_sum, lt_iSup_iff] at hc
    obtain ⟨F, hF⟩ := hc
    have hlim : Tendsto (fun i ↦ ∑ n ∈ F, a n * x i ^ (n + 1)) l (𝓝 (∑ n ∈ F, a n)) := by
      refine tendsto_finsetSum F fun n _ ↦ ?_
      have h1 : Tendsto (fun i ↦ x i ^ (n + 1)) l (𝓝 (1 ^ (n + 1))) := ENNReal.Tendsto.pow hx
      have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (ha n))
      simpa using h2
    filter_upwards [hlim.eventually (lt_mem_nhds hF)] with i hi
    exact hi.trans_le (sum_le_tsum F)
  · filter_upwards [hx1] with i hi
    refine lt_of_le_of_lt (tsum_le_tsum fun n ↦ ?_) hc
    calc a n * x i ^ (n + 1) ≤ a n * 1 := by
          gcongr
          exact pow_le_one₀ zero_le hi
      _ = a n := mul_one _

/-- `sech² h → 1` as `h ↓ 0`. -/
theorem exAP_sech_sq_tendsto :
    Tendsto (fun h : ℝ ↦ 1 / Real.cosh h ^ 2) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun h : ℝ ↦ 1 / Real.cosh h ^ 2) 0 :=
    ContinuousAt.div continuousAt_const (Real.continuous_cosh.continuousAt.pow 2)
      (pow_ne_zero 2 (Real.cosh_pos 0).ne')
  have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using h1

/-- **The zero-field susceptibility, tex 750 and 3987 (inventory entry J58, the identity).** For
`K ≥ 0`: `m(K, h)/h → 1 + Σ_{n ≥ 1} M_n(K) = χ(K)` as `h ↓ 0`, in `[0, ∞]` (monotone convergence
in `x = sech² h ↑ 1`; the limit is `∞` exactly when the moment series diverges). In the
disordered phase `m_+(K) = 0` the quotient `m(K, h)/h = (m(K, h) - m_+(K))/h` is the difference
quotient of the magnetization at zero field, so this is the one-sided zero-field
susceptibility. -/
theorem exAP_susceptibility_tendsto (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun h : ℝ ↦ ENNReal.ofReal (exAG_mag K h / h)) (𝓝[>] 0) (𝓝 (exAP_chiE K)) := by
  have hT : Tendsto (fun h : ℝ ↦ ENNReal.ofReal (Real.tanh h / h)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal exAC_tanh_div_tendsto
  have hX : Tendsto (fun h : ℝ ↦ ENNReal.ofReal (1 / Real.cosh h ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal exAP_sech_sq_tendsto
  have hX1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), ENNReal.ofReal (1 / Real.cosh h ^ 2) ≤ 1 :=
    Eventually.of_forall fun h ↦ ENNReal.ofReal_le_one.2 (exAP_sech_sq_mem h).2
  have hS := exAP_tsum_pow_tendsto (𝓝[>] 0) (fun n ↦ ENNReal.ofReal (exAE_M (n + 1) K))
    (fun _ ↦ ENNReal.ofReal_ne_top) _ hX hX1
  have hmul := ENNReal.Tendsto.mul hT (Or.inl one_ne_zero)
    ((tendsto_const_nhds (x := (1 : ℝ≥0∞))).add hS) (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (0 : ℝ) < h := hh
  have hm := exAP_magnetization K hK h hh0
  have hx := (exAP_sech_sq_mem h).1
  have h0 : ∀ n : ℕ, 0 ≤ exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1) := fun n ↦
    mul_nonneg (exAP_M_nonneg K hK _) (pow_nonneg hx.le _)
  have e : exAG_mag K h / h = Real.tanh h / h *
      (1 + ∑' n : ℕ, exAE_M (n + 1) K * (1 / Real.cosh h ^ 2) ^ (n + 1)) := by
    rw [hm.2.1]
    ring
  rw [e, ENNReal.ofReal_mul (div_nonneg (exAP_tanh_pos h hh0).le hh0.le),
    ENNReal.ofReal_add zero_le_one (tsum_nonneg h0), ENNReal.ofReal_one,
    ENNReal.ofReal_tsum_of_nonneg h0 hm.1]
  simp only [ENNReal.ofReal_mul (exAP_M_nonneg K hK _), ENNReal.ofReal_pow hx.le]

/-- **The zero-field susceptibility in the disordered phase, as a difference quotient.** For
`K ≥ 0` with `m_+(K) = 0`: `(m(K, h) - m_+(K))/h → χ(K) = 1 + Σ_{n ≥ 1} M_n(K)` in `[0, ∞]` as
`h ↓ 0`, where `m_+(K) = lim_{h ↓ 0} m(K, h)`. -/
theorem exAP_susceptibility_disordered (K : ℝ) (hK : 0 ≤ K)
    (h0 : spontaneousMagnetization K = 0) :
    Tendsto (fun h : ℝ ↦ ENNReal.ofReal ((exAG_mag K h - spontaneousMagnetization K) / h))
      (𝓝[>] 0) (𝓝 (exAP_chiE K)) := by
  simpa only [h0, sub_zero] using exAP_susceptibility_tendsto K hK

/-- **The finite case.** For `K ≥ 0` with `Σ_{n ≥ 1} M_n(K) < ∞`:
`m(K, h)/h → χ(K) = 1 + Σ_{n ≥ 1} M_n(K)` as `h ↓ 0`, a limit of real numbers. -/
theorem exAP_susceptibility_tendsto_real (K : ℝ) (hK : 0 ≤ K)
    (hs : Summable fun n : ℕ ↦ exAE_M (n + 1) K) :
    Tendsto (fun h : ℝ ↦ exAG_mag K h / h) (𝓝[>] 0) (𝓝 (exAP_chi K)) := by
  have h1 := exAP_susceptibility_tendsto K hK
  have hne : exAP_chiE K ≠ ⊤ := (exAP_chiE_ne_top_iff K hK).2 hs
  have h2 := (ENNReal.tendsto_toReal hne).comp h1
  have hchi : 0 ≤ exAP_chi K :=
    add_nonneg zero_le_one (tsum_nonneg fun n ↦ exAP_M_nonneg K hK _)
  rw [exAP_chiE_eq_ofReal K hK hs, ENNReal.toReal_ofReal hchi] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (0 : ℝ) < h := hh
  simp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (div_nonneg (exAG_mag_bounds K hK h hh0).1 hh0.le)]

/-- A finite susceptibility forces a vanishing spontaneous magnetization: for `K ≥ 0`, if
`Σ_{n ≥ 1} M_n(K) < ∞` then `m_+(K) = 0`. -/
theorem exAP_spontaneous_zero_of_summable (K : ℝ) (hK : 0 ≤ K)
    (hs : Summable fun n : ℕ ↦ exAE_M (n + 1) K) : spontaneousMagnetization K = 0 := by
  have h1 := exAP_susceptibility_tendsto_real K hK hs
  have h2 : Tendsto (fun h : ℝ ↦ h * (exAG_mag K h / h)) (𝓝[>] 0) (𝓝 (0 * exAP_chi K)) :=
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).mul h1
  rw [zero_mul] at h2
  have h3 : Tendsto (exAG_mag K) (𝓝[>] 0) (𝓝 0) := by
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : (0 : ℝ) < h := hh
    field_simp
  exact tendsto_nhds_unique (exAG_mag_tendsto K hK) h3

/-! ### The spontaneous magnetization -/

/-- **(field:spontaneous), tex 754-757 (inventory entry J60).** For `K ≥ 0`:
`m_*(K) = lim_{h ↓ 0} m(K, h) = lim_{n → ∞} √(π n) M_n(K)`, where
`m_*(K) = spontaneousMagnetization K` is the right derivative of the pressure at zero field.
The case `m_*(K) = 0` is included. -/
theorem exAP_spontaneous (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (exAG_mag K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) ∧
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.pi * n) * exAE_M n K) atTop
      (𝓝 (spontaneousMagnetization K)) :=
  ⟨exAG_mag_tendsto K hK,
    exAC_spontaneous_moment_limit_one_add (fun n ↦ exAE_M n K) (exAG_mag K)
      (spontaneousMagnetization K) (exAP_M_nonneg K hK) (exAP_M_antitone K hK) (exAP_M_zero K)
      (fun h hh ↦ (exAP_magnetization K hK h hh).2.1) (exAG_mag_tendsto K hK)⟩

/-- The magnetization in terms of `S_K(x) = Σ_{n ≥ 0} M_n(K) x^n`: for `K ≥ 0` and `h > 0`,
`m(K, h) = tanh h · S_K(sech² h)`. -/
theorem exAP_mag_eq_S (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    exAG_mag K h = Real.tanh h * ∑' n : ℕ, exAE_M n K * (1 / Real.cosh h ^ 2) ^ n := by
  have hx := exAG_one_div_cosh_sq_mem h hh.ne'
  rw [exAC_tsum_one_add (fun n ↦ exAE_M n K) (exAP_M_nonneg K hK) (exAP_M_antitone K hK)
    (exAP_M_zero K) _ hx.1.le hx.2]
  exact (exAP_magnetization K hK h hh).2.1

/-- **The Tauberian proof of (field:spontaneous), tex 3987 (inventory entry J114).** For
`K ≥ 0`, with `S_K(x) = Σ_{n ≥ 0} M_n(K) x^n` and `m_* = spontaneousMagnetization K`:

* `S_K(x)` converges for `0 ≤ x < 1`;
* `√(1 - x) S_K(x) → m_*(K)` as `x ↑ 1` (because `tanh h = √(1 - x)` on `h > 0`);
* the right derivative of the pressure at zero field exists and equals `m_*(K)` (convexity);
* the sequence `M_n(K)` is nonnegative and nonincreasing;
* if `m_*(K) > 0` then `M_n(K) ~ m_*(K)/√(π n)` (Karamata and the monotone density theorem);
* if `m_*(K) = 0` then `√n M_n(K) → 0`. -/
theorem exAP_tauberian (K : ℝ) (hK : 0 ≤ K) :
    (∀ x : ℝ, 0 ≤ x → x < 1 → Summable fun n : ℕ ↦ exAE_M n K * x ^ n) ∧
    Tendsto (fun x : ℝ ↦ Real.sqrt (1 - x) * ∑' n : ℕ, exAE_M n K * x ^ n) (𝓝[<] 1)
      (𝓝 (spontaneousMagnetization K)) ∧
    HasDerivWithinAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (spontaneousMagnetization K)
      (Set.Ici 0) 0 ∧
    (∀ n : ℕ, 0 ≤ exAE_M n K) ∧ (Antitone fun n : ℕ ↦ exAE_M n K) ∧
    (0 < spontaneousMagnetization K → Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ exAE_M n K)
      (fun n : ℕ ↦ spontaneousMagnetization K / Real.sqrt (Real.pi * n))) ∧
    (spontaneousMagnetization K = 0 →
      Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * exAE_M n K) atTop (𝓝 0)) := by
  have h0 := exAP_M_nonneg K hK
  have ha := exAP_M_antitone K hK
  have hlim : Tendsto (fun x : ℝ ↦ Real.sqrt (1 - x) * ∑' n : ℕ, exAE_M n K * x ^ n) (𝓝[<] 1)
      (𝓝 (spontaneousMagnetization K)) :=
    exAC_J114_abel_limit (fun n ↦ exAE_M n K) (exAG_mag K) _
      (fun h hh ↦ exAP_mag_eq_S K hK h hh) (exAG_mag_tendsto K hK)
  refine ⟨fun x hx0 hx1 ↦ exAC_summable_antitone _ h0 ha x hx0 hx1, hlim,
    hasDerivWithinAt_pressure_field hK, h0, ha, fun hpos ↦ ?_, fun hzero ↦ ?_⟩
  · exact exAC_J114_positive (fun n ↦ exAE_M n K) _ h0 ha hpos hlim
  · rw [hzero] at hlim
    exact exAC_J114_zero (fun n ↦ exAE_M n K) h0 ha hlim

/-- **The conditional critical-isotherm law, tex 3987-3991 (inventory entry J115).** Let
`K ≥ 0` (the paper takes `K = K_c`) and `δ > 1`. If `m(K, h)/h^{1/δ} → C` as `h ↓ 0` (the law
`m(K, h) ~ C h^{1/δ}`), then
`n^{(1 + 1/δ)/2} M_n(K) → C/Γ((1 - 1/δ)/2)`, i.e.
`M_n(K) ~ (C/Γ((1 - 1/δ)/2)) n^{-(1 + 1/δ)/2}`. The hypothesis is not asserted. -/
theorem exAP_critical_isotherm (K : ℝ) (hK : 0 ≤ K) (C δ : ℝ) (hδ : 1 < δ)
    (hlim : Tendsto (fun h : ℝ ↦ exAG_mag K h / h ^ (1 / δ)) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 + 1 / δ) / 2) * exAE_M n K) atTop
      (𝓝 (C / Real.Gamma ((1 - 1 / δ) / 2))) :=
  exAC_critical_isotherm (fun n ↦ exAE_M n K) (exAG_mag K) C δ (exAP_M_nonneg K hK)
    (exAP_M_antitone K hK) hδ (fun h hh ↦ exAP_mag_eq_S K hK h hh) hlim

/-- **The critical-isotherm law in asymptotic-equivalence form (J115).** For `K ≥ 0`, `δ > 1`
and `C ≠ 0`: if `m(K, h) ~ C h^{1/δ}` as `h ↓ 0` then
`M_n(K) ~ (C/Γ((1 - 1/δ)/2)) n^{-(1 + 1/δ)/2}` as `n → ∞`. -/
theorem exAP_critical_isotherm_equiv (K : ℝ) (hK : 0 ≤ K) (C δ : ℝ) (hδ : 1 < δ) (hC : C ≠ 0)
    (hlim : Asymptotics.IsEquivalent (𝓝[>] 0) (exAG_mag K) (fun h : ℝ ↦ C * h ^ (1 / δ))) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ exAE_M n K)
      (fun n : ℕ ↦ C / Real.Gamma ((1 - 1 / δ) / 2) * (n : ℝ) ^ (-((1 + 1 / δ) / 2))) :=
  exAC_critical_isotherm_equiv (fun n ↦ exAE_M n K) (exAG_mag K) C δ (exAP_M_nonneg K hK)
    (exAP_M_antitone K hK) hδ hC (fun h hh ↦ exAP_mag_eq_S K hK h hh) hlim

/-! ### Non-analyticity across the coexistence line -/

/-- **One-sided derivatives at zero field.** For `K ≥ 0` the pressure has right derivative
`m_+(K)` and left derivative `-m_+(K)` in `h` at `h = 0` (spin reversal). -/
theorem exAP_one_sided_derivatives (K : ℝ) (hK : 0 ≤ K) :
    HasDerivWithinAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (spontaneousMagnetization K)
      (Set.Ici 0) 0 ∧
    HasDerivWithinAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (-spontaneousMagnetization K)
      (Set.Iic 0) 0 := by
  have h1 := hasDerivWithinAt_pressure_field hK
  refine ⟨h1, ?_⟩
  have h2 : HasDerivWithinAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h)
      (spontaneousMagnetization K) (Set.Ici 0) (-(0 : ℝ)) := by
    simpa using h1
  have h3 := h2.comp (0 : ℝ) ((hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt (s := Set.Iic 0))
    (fun x hx ↦ by simpa using hx)
  have e : ((fun h : ℝ ↦ pressure (fun _ ↦ K) h) ∘ fun x : ℝ ↦ -x) =
      fun h : ℝ ↦ pressure (fun _ ↦ K) h := funext fun x ↦ pressure_neg_field _ x
  rw [e] at h3
  simpa using h3

/-- **The pressure is not differentiable in the field at `h = 0` in the ordered phase
(tex 758, inventory entry J61).** For `K > K_c` (`criticalCoupling`), `h ↦ ψ₃(K, h)` is not
differentiable at `h = 0`: its one-sided derivatives there are `±m_+(K)` with `m_+(K) > 0`. -/
theorem exAP_not_differentiable (K : ℝ) (hK : criticalCoupling < K) :
    ¬ DifferentiableAt ℝ (fun h : ℝ ↦ pressure (fun _ ↦ K) h) 0 := by
  intro hd
  have hK0 : 0 ≤ K := criticalCoupling_pos.le.trans hK.le
  have hpos := spontaneousMagnetization_pos_of_criticalCoupling_lt hK
  obtain ⟨hr, hl⟩ := exAP_one_sided_derivatives K hK0
  have h1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hr
  have h2 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hl
  linarith

/-- **The pressure is not analytic across the coexistence line (tex 758, inventory entry
J61).** For `K > K_c`, `h ↦ ψ₃(K, h)` is not real-analytic at `h = 0`, although the series and
the product of Theorem field:global converge there with the uniform error `√(π/R)`. -/
theorem exAP_not_analytic (K : ℝ) (hK : criticalCoupling < K) :
    ¬ AnalyticAt ℝ (fun h : ℝ ↦ pressure (fun _ ↦ K) h) 0 :=
  fun ha ↦ exAP_not_differentiable K hK ha.differentiableAt

end Ising3D
