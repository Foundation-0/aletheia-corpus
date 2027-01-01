import Ising.PaperII.Moments.Asymptotics.Karamata
import Ising.PaperII.Moments.Asymptotics.Density

/-!
# Stage ExAC: moment asymptotics from the Abelian limit at `x → 1⁻`

Generic consequences of Karamata's theorem (`exAC_karamata`) and of the monotone density theorem
(`exAC_monotone_density`), in the form used by `cubic_ising_onsager.tex`, l. 754-757 and
l. 3987-3991. The sequence `a` stands for the moments `M_n(K)` (nonnegative and nonincreasing),
`x = sech² h`, and `mag h = tanh h * ∑ a n x^n` stands for the magnetisation `m(K, h)`. No Ising
object occurs.

* `exAC_karamata_tsum`: Karamata's theorem with `tsum` and a summability hypothesis.
* `exAC_karamata_density`: `(1 - x)^ρ ∑ a n x^n → C` gives `n^(1 - ρ) a n → C / Γ(ρ)`.
* `exAC_sqrt_density`: the index `1/2`: `√(1 - x) ∑ a n x^n → m` gives `√(π n) a n → m`
  (all real `m`, including `m = 0`); `exAC_moment_equiv` is the equivalence
  `a n ~ m / √(π n)` for `m ≠ 0`.
* `exAC_fieldOf`, `exAC_abel_of_field`: the change of variable `x = sech² h`, `tanh h = √(1 - x)`.
* `exAC_spontaneous_moment_limit` (and the variant `exAC_spontaneous_moment_limit_one_add` with
  the series written as `1 + ∑_{n ≥ 1}`): `lim_{h ↓ 0} mag h = m` gives `√(π n) a n → m`.
* `exAC_critical_isotherm`, `exAC_critical_isotherm_equiv`: `mag h ~ C h^(1/δ)` with `δ > 1`
  gives `a n ~ C n^(-(1 + 1/δ)/2) / Γ((1 - 1/δ)/2)`.
-/

set_option autoImplicit false

namespace Ising3D

open Filter Topology Set

/-- Karamata's Tauberian theorem for power series, stated with `tsum` and a summability
hypothesis on `(0, 1)` (without summability the `tsum` would be the junk value `0`). -/
theorem exAC_karamata_tsum (a : ℕ → ℝ) (ρ C : ℝ) (ha : ∀ n, 0 ≤ a n) (hρ : 0 < ρ)
    (hs : ∀ x ∈ Ioo (0 : ℝ) 1, Summable (fun n : ℕ => a n * x ^ n))
    (hlim : Tendsto (fun x : ℝ => (1 - x) ^ ρ * ∑' n : ℕ, a n * x ^ n) (𝓝[<] 1) (𝓝 C)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-ρ) * ∑ k ∈ Finset.range (n + 1), a k) atTop
      (𝓝 (C / Real.Gamma (1 + ρ))) :=
  exAC_karamata a (fun x => ∑' n : ℕ, a n * x ^ n) ρ C ha hρ (fun x hx => (hs x hx).hasSum) hlim

/-- Karamata's theorem followed by the monotone density theorem: if `a` is nonnegative and
nonincreasing, `ρ > 0` and `(1 - x)^ρ ∑ a n x^n → C` as `x → 1⁻`, then
`n^(1 - ρ) a n → C / Γ(ρ)`. The series converges on `[0, 1)` automatically
(`exAC_summable_antitone`). -/
theorem exAC_karamata_density (a : ℕ → ℝ) (ρ C : ℝ) (ha0 : ∀ n, 0 ≤ a n) (ha : Antitone a)
    (hρ : 0 < ρ)
    (hlim : Tendsto (fun x : ℝ => (1 - x) ^ ρ * ∑' n : ℕ, a n * x ^ n) (𝓝[<] 1) (𝓝 C)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - ρ) * a n) atTop (𝓝 (C / Real.Gamma ρ)) := by
  have hK := exAC_karamata_tsum a ρ C ha0 hρ
    (fun x hx => exAC_summable_antitone a ha0 ha x hx.1.le hx.2) hlim
  have hD := exAC_monotone_density a ρ _ ha hK
  have hG : Real.Gamma (1 + ρ) = ρ * Real.Gamma ρ := by
    rw [add_comm, Real.Gamma_add_one hρ.ne']
  have hG0 : Real.Gamma ρ ≠ 0 := (Real.Gamma_pos_of_pos hρ).ne'
  have e : ρ * (C / Real.Gamma (1 + ρ)) = C / Real.Gamma ρ := by
    rw [hG]
    field_simp
  rwa [e] at hD

/-- The index `1/2` (`cubic_ising_onsager.tex`, l. 3987): if `a` is nonnegative and
nonincreasing and `√(1 - x) ∑ a n x^n → m` as `x → 1⁻`, then `√(π n) a n → m`. The case
`m = 0` is included. -/
theorem exAC_sqrt_density (a : ℕ → ℝ) (m : ℝ) (ha0 : ∀ n, 0 ≤ a n) (ha : Antitone a)
    (hlim : Tendsto (fun x : ℝ => √(1 - x) * ∑' n : ℕ, a n * x ^ n) (𝓝[<] 1) (𝓝 m)) :
    Tendsto (fun n : ℕ => √(Real.pi * n) * a n) atTop (𝓝 m) := by
  have h1 : Tendsto (fun x : ℝ => (1 - x) ^ (1 / 2 : ℝ) * ∑' n : ℕ, a n * x ^ n) (𝓝[<] 1)
      (𝓝 m) := by
    simpa only [Real.sqrt_eq_rpow] using hlim
  have h2 := exAC_karamata_density a (1 / 2) m ha0 ha (by norm_num) h1
  rw [Real.Gamma_one_half_eq] at h2
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h3 := h2.const_mul (√Real.pi)
  have e : √Real.pi * (m / √Real.pi) = m := by
    field_simp
  rw [e] at h3
  refine h3.congr fun n => ?_
  have e2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow (n : ℝ), e2]
  ring

/-- The equivalence form of the index-`1/2` statement (`cubic_ising_onsager.tex`, l. 3987,
"Karamata's power-series Tauberian theorem and the monotone density theorem give
`M_n ~ m_* / √(π n)`"): for `m ≠ 0`. -/
theorem exAC_moment_equiv (a : ℕ → ℝ) (m : ℝ) (ha0 : ∀ n, 0 ≤ a n) (ha : Antitone a)
    (hm : m ≠ 0)
    (hlim : Tendsto (fun x : ℝ => √(1 - x) * ∑' n : ℕ, a n * x ^ n) (𝓝[<] 1) (𝓝 m)) :
    Asymptotics.IsEquivalent atTop a (fun n : ℕ => m / √(Real.pi * n)) := by
  have hne : ∀ᶠ n : ℕ in atTop, m / √(Real.pi * n) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact div_ne_zero hm (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hn0)).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have h := (exAC_sqrt_density a m ha0 ha hlim).div_const m
  rw [div_self hm] at h
  refine h.congr fun n => ?_
  simp only [Pi.div_apply]
  rw [div_div_eq_mul_div, mul_comm]

/-- The field `h ≥ 0` with `sech² h = x`, namely `h = arsinh √((1 - x)/x)`, for `0 < x ≤ 1`. -/
noncomputable def exAC_fieldOf (x : ℝ) : ℝ := Real.arsinh (√((1 - x) / x))

/-- `exAC_fieldOf x > 0` for `0 < x < 1`. -/
theorem exAC_fieldOf_pos (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < exAC_fieldOf x := by
  unfold exAC_fieldOf
  rw [Real.arsinh_pos_iff]
  exact Real.sqrt_pos.mpr (div_pos (by linarith [hx.2]) hx.1)

/-- `sech² (exAC_fieldOf x) = x` for `0 < x < 1`. -/
theorem exAC_fieldOf_cosh (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    1 / Real.cosh (exAC_fieldOf x) ^ 2 = x := by
  have hx0 : 0 < x := hx.1
  have h1 : 0 ≤ (1 - x) / x := div_nonneg (by linarith [hx.2]) hx0.le
  unfold exAC_fieldOf
  rw [Real.cosh_arsinh, Real.sq_sqrt (by positivity), Real.sq_sqrt h1]
  field_simp
  ring

/-- `tanh (exAC_fieldOf x) = √(1 - x)` for `0 < x < 1`. -/
theorem exAC_fieldOf_tanh (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.tanh (exAC_fieldOf x) = √(1 - x) := by
  have hx0 : 0 < x := hx.1
  have h1 : 0 ≤ (1 - x) / x := div_nonneg (by linarith [hx.2]) hx0.le
  rw [Real.tanh_eq_sinh_div_cosh]
  unfold exAC_fieldOf
  rw [Real.sinh_arsinh, Real.cosh_arsinh, Real.sq_sqrt h1, ← Real.sqrt_div h1]
  congr 1
  field_simp
  ring

/-- `exAC_fieldOf x → 0⁺` as `x → 1⁻`. -/
theorem exAC_fieldOf_tendsto : Tendsto exAC_fieldOf (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : ContinuousAt exAC_fieldOf 1 := by
      unfold exAC_fieldOf
      have h1 : ContinuousAt (fun x : ℝ => (1 - x) / x) 1 :=
        (continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero
      exact Real.continuous_arsinh.continuousAt.comp
        (Real.continuous_sqrt.continuousAt.comp h1)
    have h := hc.tendsto
    have e : exAC_fieldOf 1 = 0 := by
      simp [exAC_fieldOf]
    rw [e] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    exact exAC_fieldOf_pos x hx

/-- The change of variable `x = sech² h` (`cubic_ising_onsager.tex`, l. 3987: "then
`√(1 - x) S_K(x) → m_*(K)` as `x ↑ 1`, because `tanh h = √(1 - x)` on `h > 0`"): a limit of
`tanh h * S(sech² h)` as `h ↓ 0` is a limit of `√(1 - x) * S(x)` as `x ↑ 1`. -/
theorem exAC_abel_of_field (S : ℝ → ℝ) (m : ℝ)
    (hlim : Tendsto (fun h : ℝ => Real.tanh h * S (1 / Real.cosh h ^ 2)) (𝓝[>] 0) (𝓝 m)) :
    Tendsto (fun x : ℝ => √(1 - x) * S x) (𝓝[<] 1) (𝓝 m) := by
  refine (hlim.comp exAC_fieldOf_tendsto).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  simp only [Function.comp_apply, exAC_fieldOf_cosh x hx, exAC_fieldOf_tanh x hx]

/-- The generic form of the second equality of (field:spontaneous)
(`cubic_ising_onsager.tex`, l. 754-757 and l. 3987). Let `a` be nonnegative and nonincreasing
(the moments `M_n(K)`, with `a 0 = M_0`), and let `mag h = tanh h * ∑_{n ≥ 0} a n (sech² h)^n`
for `h > 0` (the magnetisation, (field:magnetization)). If `mag h → m` as `h ↓ 0`, then
`√(π n) a n → m`. Every real `m` is allowed, in particular `m = 0`. -/
theorem exAC_spontaneous_moment_limit (a : ℕ → ℝ) (mag : ℝ → ℝ) (m : ℝ)
    (ha0 : ∀ n, 0 ≤ a n) (ha : Antitone a)
    (hmag : ∀ h : ℝ, 0 < h →
      mag h = Real.tanh h * ∑' n : ℕ, a n * (1 / Real.cosh h ^ 2) ^ n)
    (hlim : Tendsto mag (𝓝[>] 0) (𝓝 m)) :
    Tendsto (fun n : ℕ => √(Real.pi * n) * a n) atTop (𝓝 m) := by
  refine exAC_sqrt_density a m ha0 ha
    (exAC_abel_of_field (fun x => ∑' n : ℕ, a n * x ^ n) m ?_)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact hmag h hh

/-- For a nonnegative nonincreasing sequence with `a 0 = 1` and `0 ≤ x < 1`,
`∑_{n ≥ 0} a n x^n = 1 + ∑_{n ≥ 1} a n x^n`. -/
theorem exAC_tsum_one_add (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (ha : Antitone a) (h0 : a 0 = 1)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑' n : ℕ, a n * x ^ n = 1 + ∑' n : ℕ, a (n + 1) * x ^ (n + 1) := by
  rw [(exAC_summable_antitone a ha0 ha x hx0 hx1).tsum_eq_zero_add, h0, pow_zero, mul_one]

/-- The second equality of (field:spontaneous) with the series written as in
(field:magnetization), `m(K, h) = tanh h (1 + ∑_{n ≥ 1} M_n x^n)`, `x = sech² h`
(`cubic_ising_onsager.tex`, l. 746-748 and 754-757): if `M` is nonnegative and nonincreasing
with `M 0 = 1` and `mag h → m` as `h ↓ 0`, then `√(π n) M n → m`. -/
theorem exAC_spontaneous_moment_limit_one_add (M : ℕ → ℝ) (mag : ℝ → ℝ) (m : ℝ)
    (hM0 : ∀ n, 0 ≤ M n) (hM : Antitone M) (h0 : M 0 = 1)
    (hmag : ∀ h : ℝ, 0 < h → mag h =
      Real.tanh h * (1 + ∑' n : ℕ, M (n + 1) * (1 / Real.cosh h ^ 2) ^ (n + 1)))
    (hlim : Tendsto mag (𝓝[>] 0) (𝓝 m)) :
    Tendsto (fun n : ℕ => √(Real.pi * n) * M n) atTop (𝓝 m) := by
  refine exAC_spontaneous_moment_limit M mag m hM0 hM (fun h hh => ?_) hlim
  have hc : 1 < Real.cosh h := Real.one_lt_cosh.mpr hh.ne'
  have hx0 : (0 : ℝ) ≤ 1 / Real.cosh h ^ 2 := by positivity
  have hx1 : 1 / Real.cosh h ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  rw [hmag h hh, exAC_tsum_one_add M hM0 hM h0 _ hx0 hx1]

/-- `tanh h / h → 1` as `h ↓ 0`. -/
theorem exAC_tanh_div_tendsto : Tendsto (fun h : ℝ => Real.tanh h / h) (𝓝[>] 0) (𝓝 1) := by
  have hs := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sinh 0)).mono_left
    (nhdsGT_le_nhdsNE (0 : ℝ))
  have hc : Tendsto Real.cosh (𝓝[>] 0) (𝓝 (Real.cosh 0)) :=
    (Real.continuous_cosh.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := hs.div hc (by rw [Real.cosh_zero]; exact one_ne_zero)
  rw [Real.cosh_zero, div_one] at h
  refine h.congr fun t => ?_
  simp only [Pi.div_apply, zero_add, Real.sinh_zero, sub_zero, smul_eq_mul]
  rw [Real.tanh_eq_sinh_div_cosh]
  ring

/-- The generic form of the conditional critical-isotherm remark
(`cubic_ising_onsager.tex`, l. 3987-3991). Let `a` be nonnegative and nonincreasing and let
`mag h = tanh h * ∑ a n (sech² h)^n` for `h > 0`. If `δ > 1` and `mag h / h^(1/δ) → C` as
`h ↓ 0` (that is, `mag h ~ C h^(1/δ)`), then
`n^((1 + 1/δ)/2) a n → C / Γ((1 - 1/δ)/2)`. The value `C = 0` is allowed. -/
theorem exAC_critical_isotherm (a : ℕ → ℝ) (mag : ℝ → ℝ) (C δ : ℝ)
    (ha0 : ∀ n, 0 ≤ a n) (ha : Antitone a) (hδ : 1 < δ)
    (hmag : ∀ h : ℝ, 0 < h →
      mag h = Real.tanh h * ∑' n : ℕ, a n * (1 / Real.cosh h ^ 2) ^ n)
    (hlim : Tendsto (fun h : ℝ => mag h / h ^ (1 / δ)) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 + 1 / δ) / 2) * a n) atTop
      (𝓝 (C / Real.Gamma ((1 - 1 / δ) / 2))) := by
  have hδ0 : 0 < δ := by linarith
  have hinv : 1 / δ < 1 := by
    rw [div_lt_one hδ0]
    exact hδ
  have hρ : 0 < (1 - 1 / δ) / 2 := by linarith
  -- `mag h * (tanh h)^(-1/δ) → C`
  have h1 : Tendsto (fun h : ℝ => mag h * Real.tanh h ^ (-(1 / δ))) (𝓝[>] 0) (𝓝 C) := by
    have hr : Tendsto (fun h : ℝ => (Real.tanh h / h) ^ (-(1 / δ))) (𝓝[>] 0) (𝓝 1) := by
      have h := exAC_tanh_div_tendsto.rpow_const (p := -(1 / δ)) (Or.inl one_ne_zero)
      rwa [Real.one_rpow] at h
    have h := hlim.mul hr
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : (0 : ℝ) < h := hh
    have ht : 0 < Real.tanh h := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hh0) (Real.cosh_pos h)
    have hp : 0 < h ^ (1 / δ) := Real.rpow_pos_of_pos hh0 _
    rw [Real.div_rpow ht.le hh0.le, Real.rpow_neg hh0.le, div_inv_eq_mul]
    field_simp
  -- the Abelian limit in the variable `x`
  have h2 : Tendsto (fun x : ℝ => (1 - x) ^ ((1 - 1 / δ) / 2) * ∑' n : ℕ, a n * x ^ n)
      (𝓝[<] 1) (𝓝 C) := by
    refine (h1.comp exAC_fieldOf_tendsto).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    simp only [Function.comp_apply]
    rw [hmag _ (exAC_fieldOf_pos x hx), exAC_fieldOf_cosh x hx, exAC_fieldOf_tanh x hx]
    have e : (1 - x) ^ ((1 - 1 / δ) / 2) = √(1 - x) * √(1 - x) ^ (-(1 / δ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h1x.le, ← Real.rpow_add h1x]
      congr 1
      ring
    rw [e]
    ring
  have h3 := exAC_karamata_density a ((1 - 1 / δ) / 2) C ha0 ha hρ h2
  have e : 1 - (1 - 1 / δ) / 2 = (1 + 1 / δ) / 2 := by ring
  rwa [e] at h3

/-- The equivalence form of the conditional critical-isotherm remark
(`cubic_ising_onsager.tex`, l. 3987-3991): if `mag h ~ C h^(1/δ)` as `h ↓ 0` with `δ > 1` and
`C ≠ 0`, then `a n ~ C / Γ((1 - 1/δ)/2) * n^(-(1 + 1/δ)/2)`. -/
theorem exAC_critical_isotherm_equiv (a : ℕ → ℝ) (mag : ℝ → ℝ) (C δ : ℝ)
    (ha0 : ∀ n, 0 ≤ a n) (ha : Antitone a) (hδ : 1 < δ) (hC : C ≠ 0)
    (hmag : ∀ h : ℝ, 0 < h →
      mag h = Real.tanh h * ∑' n : ℕ, a n * (1 / Real.cosh h ^ 2) ^ n)
    (hlim : Asymptotics.IsEquivalent (𝓝[>] 0) mag (fun h : ℝ => C * h ^ (1 / δ))) :
    Asymptotics.IsEquivalent atTop a
      (fun n : ℕ => C / Real.Gamma ((1 - 1 / δ) / 2) * (n : ℝ) ^ (-((1 + 1 / δ) / 2))) := by
  have hδ0 : 0 < δ := by linarith
  have hinv : 1 / δ < 1 := by
    rw [div_lt_one hδ0]
    exact hδ
  have hG : 0 < Real.Gamma ((1 - 1 / δ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hne0 : ∀ᶠ h : ℝ in 𝓝[>] 0, C * h ^ (1 / δ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_ne_zero hC (Real.rpow_pos_of_pos hh _).ne'
  have h1 : Tendsto (fun h : ℝ => mag h / h ^ (1 / δ)) (𝓝[>] 0) (𝓝 C) := by
    have h := ((Asymptotics.isEquivalent_iff_tendsto_one hne0).mp hlim).const_mul C
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hp : h ^ (1 / δ) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    simp only [Pi.div_apply]
    field_simp
  have h2 := exAC_critical_isotherm a mag C δ ha0 ha hδ hmag h1
  have hne : ∀ᶠ n : ℕ in atTop,
      C / Real.Gamma ((1 - 1 / δ) / 2) * (n : ℝ) ^ (-((1 + 1 / δ) / 2)) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact mul_ne_zero (div_ne_zero hC hG.ne') (Real.rpow_pos_of_pos hn0 _).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have h3 := h2.div_const (C / Real.Gamma ((1 - 1 / δ) / 2))
  rw [div_self (div_ne_zero hC hG.ne')] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp : 0 < (n : ℝ) ^ ((1 + 1 / δ) / 2) := Real.rpow_pos_of_pos hn0 _
  simp only [Pi.div_apply]
  rw [Real.rpow_neg hn0.le]
  field_simp

end Ising3D
