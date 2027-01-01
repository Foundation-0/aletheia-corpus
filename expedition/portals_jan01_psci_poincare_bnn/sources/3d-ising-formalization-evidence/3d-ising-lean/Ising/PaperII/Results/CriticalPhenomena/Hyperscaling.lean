import Ising.PaperII.Results.Definitions.Model
import Ising.PaperII.Results.CriticalPhenomena.TemperatureAndHeatBounds

/-!
# Paper II, section 8.3: the hyperscaling estimate of `α` (C78)

The statement is word for word the challenge theorem of `IsingGaloisPressure/Challenge.lean`. It is
conditional, as in the paper: the hypotheses are the paper's assumptions on the correlation length,
the renormalized coupling, the corrections, and hyperscaling.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory

noncomputable section

namespace IsingGalois

/-- The derivative of `artanh` on `(-1, 1)`: `artanh' x = 1 / (1 - x²)`. -/
theorem chHy_aux_hasDerivAt_artanh {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    HasDerivAt Real.artanh (1 / (1 - x ^ 2)) x := by
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  have hev : Real.artanh =ᶠ[𝓝 x] fun y ↦ 1 / 2 * (Real.log (1 + y) - Real.log (1 - y)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have h1 : 0 < 1 + y := by linarith [hy.1]
    have h2 : 0 < 1 - y := by linarith [hy.2]
    rw [Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩, Real.log_div h1.ne' h2.ne']
  have ha : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
  have hb : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
  have hd := ((ha.log h1.ne').sub (hb.log h2.ne')).const_mul (1 / 2 : ℝ)
  have h3 : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith
  convert hd.congr_of_eventuallyEq hev using 1
  field_simp
  ring

/-- Near `tanh K` from below, `(tanh K - v) · artanh' v / (K - artanh v) → 1`. -/
theorem chHy_aux_tendsto_slope_ratio (K : ℝ) :
    Tendsto (fun v ↦ (Real.tanh K - v) * (1 / (1 - v ^ 2)) / (K - Real.artanh v))
      (𝓝[<] Real.tanh K) (𝓝 1) := by
  set vc := Real.tanh K with hvc_def
  have hvc : vc ∈ Set.Ioo (-1) 1 := ⟨Real.neg_one_lt_tanh K, Real.tanh_lt_one K⟩
  have hne : (1 : ℝ) - vc ^ 2 ≠ 0 := by nlinarith [hvc.1, hvc.2]
  have hd := chHy_aux_hasDerivAt_artanh hvc
  have hs : Tendsto (slope Real.artanh vc) (𝓝[<] vc) (𝓝 (1 / (1 - vc ^ 2))) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono _ fun y hy ↦ ne_of_lt hy)
  have hc : Tendsto (fun v : ℝ ↦ 1 / (1 - v ^ 2)) (𝓝[<] vc) (𝓝 (1 / (1 - vc ^ 2))) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hca : ContinuousAt (fun v : ℝ ↦ 1 / (1 - v ^ 2)) vc :=
      continuousAt_const.div (continuous_const.sub (continuous_pow 2)).continuousAt hne
    exact hca.tendsto
  have hlim := hc.div hs (by simpa using hne)
  rw [div_self (by simpa using hne)] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hK : Real.artanh vc = K := Real.artanh_tanh K
  rw [Pi.div_apply, slope_def_field, hK]
  have h1 : vc - v ≠ 0 := sub_ne_zero.mpr (ne_of_gt hv)
  rcases eq_or_ne (K - Real.artanh v) 0 with h | h
  · have : Real.artanh v - K = 0 := by linarith
    simp [h, this]
  · have h' : Real.artanh v - K ≠ 0 := fun h'' ↦ h (by linarith)
    have h1' : v - vc ≠ 0 := fun h'' ↦ h1 (by linarith)
    field_simp
    ring

/-- Under the hypotheses of C78, eventually as `v ↑ tanh K`: `-1 < v < tanh K`, `τ v > 0`,
`ℓ v > 0` and `Y v > 0`. -/
theorem chHy_aux_eventually_pos (K ν ℓp g : ℝ) (Y ℓ : ℝ → ℝ) (hK : 0 < K) (hℓp : 0 < ℓp)
    (hg : 0 < g)
    (h1 : Tendsto (fun v ↦ ℓ v * (1 - Real.artanh v / K) ^ ν) (𝓝[<] Real.tanh K) (𝓝 ℓp))
    (h2 : Tendsto (fun v ↦ 2 * Y v / ℓ v ^ 3) (𝓝[<] Real.tanh K) (𝓝 g)) :
    ∀ᶠ v in 𝓝[<] Real.tanh K, -1 < v ∧ v < Real.tanh K ∧ 0 < 1 - Real.artanh v / K ∧
      0 < ℓ v ∧ 0 < Y v := by
  have hm1 : ∀ᶠ v in 𝓝[<] Real.tanh K, -1 < v :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (Real.neg_one_lt_tanh K))
  filter_upwards [hm1, self_mem_nhdsWithin, h1.eventually (lt_mem_nhds hℓp),
    h2.eventually (lt_mem_nhds hg)] with v hv1 hv2 hv3 hv4
  have hlt : Real.artanh v < K := by
    have := Real.artanh_lt_artanh hv1 (Real.tanh_lt_one K) hv2
    rwa [Real.artanh_tanh] at this
  have hτ : 0 < 1 - Real.artanh v / K := by
    have : Real.artanh v / K < 1 := (div_lt_one hK).mpr hlt
    linarith
  have hℓ : 0 < ℓ v := pos_of_mul_pos_left hv3 (Real.rpow_pos_of_pos hτ ν).le
  have hY : 0 < 2 * Y v := by
    have := mul_pos hv4 (pow_pos hℓ 3)
    rwa [div_mul_cancel₀ _ (pow_pos hℓ 3).ne'] at this
  exact ⟨hv1, hv2, hτ, hℓ, by linarith⟩

/-- First half of C78 for a general `Y`: `Y τ^{3ν} → g ℓ₊³ / 2`. -/
theorem chHy_aux_tendsto_rescaled (K ν ℓp g : ℝ) (Y ℓ : ℝ → ℝ) (hK : 0 < K) (hℓp : 0 < ℓp)
    (hg : 0 < g)
    (h1 : Tendsto (fun v ↦ ℓ v * (1 - Real.artanh v / K) ^ ν) (𝓝[<] Real.tanh K) (𝓝 ℓp))
    (h2 : Tendsto (fun v ↦ 2 * Y v / ℓ v ^ 3) (𝓝[<] Real.tanh K) (𝓝 g)) :
    Tendsto (fun v ↦ Y v * (1 - Real.artanh v / K) ^ (3 * ν)) (𝓝[<] Real.tanh K)
      (𝓝 (g * ℓp ^ 3 / 2)) := by
  have hlim := (h2.div_const 2).mul (h1.pow 3)
  rw [show g / 2 * ℓp ^ 3 = g * ℓp ^ 3 / 2 by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [chHy_aux_eventually_pos K ν ℓp g Y ℓ hK hℓp hg h1 h2] with v hv
  obtain ⟨-, -, hτ, hℓ, -⟩ := hv
  have hpow : (1 - Real.artanh v / K) ^ (3 * ν) = ((1 - Real.artanh v / K) ^ ν) ^ 3 := by
    rw [mul_comm, Real.rpow_mul hτ.le, Real.rpow_ofNat]
  rw [hpow]
  field_simp

/-- Second half of C78 for a general `Y`: `(tanh K - v) · d/dv log Y → 3ν` as `v ↑ tanh K`. -/
theorem chHy_aux_tendsto_logDeriv (K ν ℓp g : ℝ) (Y ℓ : ℝ → ℝ) (hK : 0 < K) (hℓp : 0 < ℓp)
    (hg : 0 < g)
    (h1 : Tendsto (fun v ↦ ℓ v * (1 - Real.artanh v / K) ^ ν) (𝓝[<] Real.tanh K) (𝓝 ℓp))
    (h2 : Tendsto (fun v ↦ 2 * Y v / ℓ v ^ 3) (𝓝[<] Real.tanh K) (𝓝 g))
    (h3 : ∀ᶠ v in 𝓝[<] Real.tanh K, DifferentiableAt ℝ Y v ∧ DifferentiableAt ℝ ℓ v)
    (h4 : Tendsto (fun v ↦ (Real.tanh K - v) *
      deriv (fun w ↦ Real.log (ℓ w * (1 - Real.artanh w / K) ^ ν)) v) (𝓝[<] Real.tanh K) (𝓝 0))
    (h5 : Tendsto (fun v ↦ (Real.tanh K - v) * deriv (fun w ↦ Real.log (2 * Y w / ℓ w ^ 3)) v)
      (𝓝[<] Real.tanh K) (𝓝 0)) :
    Tendsto (fun v ↦ (Real.tanh K - v) * deriv (fun w ↦ Real.log (Y w)) v) (𝓝[<] Real.tanh K)
      (𝓝 (3 * ν)) := by
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((chHy_aux_eventually_pos K ν ℓp g Y ℓ hK hℓp hg h1 h2).and h3)
  have hlim := (h5.add (h4.const_mul 3)).add ((chHy_aux_tendsto_slope_ratio K).const_mul (3 * ν))
  rw [show (0 : ℝ) + 3 * 0 + 3 * ν * 1 = 3 * ν by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hl] with v hv
  obtain ⟨⟨hv1, hv2, hτ, hℓ, hY⟩, hdY, hdℓ⟩ := hsub hv
  have hvI : v ∈ Set.Ioo (-1) 1 := ⟨hv1, hv2.trans (Real.tanh_lt_one K)⟩
  have hτd : HasDerivAt (fun w ↦ 1 - Real.artanh w / K) (-(1 / (1 - v ^ 2) / K)) v :=
    ((chHy_aux_hasDerivAt_artanh hvI).div_const K).const_sub 1
  have hdh : DifferentiableAt ℝ (fun w ↦ 2 * Y w / ℓ w ^ 3) v :=
    (hdY.const_mul 2).div (hdℓ.pow 3) (pow_pos hℓ 3).ne'
  have hdf : DifferentiableAt ℝ (fun w ↦ ℓ w * (1 - Real.artanh w / K) ^ ν) v :=
    hdℓ.mul (hτd.differentiableAt.rpow_const (Or.inl hτ.ne'))
  have hD1 := (hdh.log (by positivity)).hasDerivAt
  have hD2 := (hdf.log (mul_pos hℓ (Real.rpow_pos_of_pos hτ ν)).ne').hasDerivAt
  have hD3 := hτd.log hτ.ne'
  have hsum := ((hD1.add (hD2.const_mul 3)).sub (hD3.const_mul (3 * ν))).sub_const (Real.log 2)
  have heq : (fun w ↦ Real.log (Y w)) =ᶠ[𝓝 v] fun w ↦ Real.log (2 * Y w / ℓ w ^ 3) +
      3 * Real.log (ℓ w * (1 - Real.artanh w / K) ^ ν) -
      3 * ν * Real.log (1 - Real.artanh w / K) - Real.log 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with w hw
    obtain ⟨⟨-, -, hτw, hℓw, hYw⟩, -, -⟩ := hsub hw
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hYw.ne',
      Real.log_pow, Real.log_mul hℓw.ne' (Real.rpow_pos_of_pos hτw ν).ne', Real.log_rpow hτw]
    ring
  have hderiv : deriv (fun w ↦ Real.log (Y w)) v = _ := heq.deriv_eq.trans hsum.deriv
  rw [hderiv]
  have hKa : K - Real.artanh v ≠ 0 := by
    have : Real.artanh v / K < 1 := by linarith
    have := (div_lt_one hK).mp this
    linarith
  field_simp
  ring

set_option linter.unusedVariables false in
/-- **C78 (section 8.3, eq:critical-magnetic; conditional, as in the paper).** Write `v = tanh K`,
`v_c = tanh K_c`, `τ = 1 - K/K_c` and `Y(v) = -χ₄/(2χ₂²)` with `χ_j = ∂_h^j ψ_3D|_{h=0}` at
`K = artanh v`. Suppose that, as `v ↑ v_c`, a length `ℓ` (the paper's second-moment correlation
length; here any function) satisfies `ℓ τ^ν → ℓ₊ > 0` (`ℓ ∼ ℓ₊ τ^{-ν}`), that `g₄ = 2Y/ℓ³`
tends to a limit `g > 0`, that `Y` and `ℓ` are differentiable near `v_c` from below, that the
power-law corrections can be differentiated term by term (`(v_c - v) d/dv log(ℓ τ^ν) → 0` and
`(v_c - v) d/dv log g₄ → 0`), and hyperscaling `α = 2 - 3ν`. Then `Y` diverges with exponent `3ν`
(`Y τ^{3ν} → g ℓ₊³/2`) and `α = 2 - lim_{v ↑ v_c} (v_c - v) d/dv log Y(v)`. -/
theorem hyperscaling_alpha (ν α ℓp g : ℝ) (ℓ : ℝ → ℝ) (hν : 0 < ν) (hℓp : 0 < ℓp) (hg : 0 < g)
    (hα : α = 2 - 3 * ν) :
    let vc := Real.tanh critCoupling
    let τ : ℝ → ℝ := fun v ↦ 1 - Real.artanh v / critCoupling
    let Y : ℝ → ℝ := fun v ↦
      -iteratedDeriv 4 (pressure3D (Real.exp (-4 * Real.artanh v))) 0 /
        (2 * iteratedDeriv 2 (pressure3D (Real.exp (-4 * Real.artanh v))) 0 ^ 2)
    Tendsto (fun v ↦ ℓ v * τ v ^ ν) (𝓝[<] vc) (𝓝 ℓp) →
    Tendsto (fun v ↦ 2 * Y v / ℓ v ^ 3) (𝓝[<] vc) (𝓝 g) →
    (∀ᶠ v in 𝓝[<] vc, DifferentiableAt ℝ Y v ∧ DifferentiableAt ℝ ℓ v) →
    Tendsto (fun v ↦ (vc - v) * deriv (fun w ↦ Real.log (ℓ w * τ w ^ ν)) v) (𝓝[<] vc) (𝓝 0) →
    Tendsto (fun v ↦ (vc - v) * deriv (fun w ↦ Real.log (2 * Y w / ℓ w ^ 3)) v) (𝓝[<] vc)
      (𝓝 0) →
    Tendsto (fun v ↦ Y v * τ v ^ (3 * ν)) (𝓝[<] vc) (𝓝 (g * ℓp ^ 3 / 2)) ∧
      Tendsto (fun v ↦ (vc - v) * deriv (fun w ↦ Real.log (Y w)) v) (𝓝[<] vc) (𝓝 (2 - α)) := by
  intro vc τ Y h1 h2 h3 h4 h5
  have hK : 0 < critCoupling := critical_temperature_bounds.2.2.1.1
  refine ⟨chHy_aux_tendsto_rescaled critCoupling ν ℓp g Y ℓ hK hℓp hg h1 h2, ?_⟩
  rw [hα, show (2 : ℝ) - (2 - 3 * ν) = 3 * ν by ring]
  exact chHy_aux_tendsto_logDeriv critCoupling ν ℓp g Y ℓ hK hℓp hg h1 h2 h3 h4 h5

end IsingGalois
