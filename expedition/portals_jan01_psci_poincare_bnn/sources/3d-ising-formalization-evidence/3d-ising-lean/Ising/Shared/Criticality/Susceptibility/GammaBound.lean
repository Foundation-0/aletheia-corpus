import Ising.Shared.Criticality.Susceptibility.MeanField

/-!
# The susceptibility exponent: the bound `γ ≥ 1` and the change of variable `v = tanh β`

The susceptibility exponent is the limit, if it exists, of
`log χ(β) / log (1 / (β_c - β))` as `β ↑ β_c`. This file contains the two analytic facts that
turn a local expansion of `χ` in the variable `v = tanh β` into a statement about this limit.

* `suscGamma_one_le_of_tendsto`: if the limit exists, it is at least `1`. By the mean-field
  bound `χ(β) ≥ 1 / (6 (β_c - β))` (`susceptibility_meanField_bound`),
  `log χ(β) ≥ ℓ(β) - log 6` with `ℓ(β) = log (1 / (β_c - β)) → +∞`, so the ratio is at least
  `1 - log 6 / ℓ(β) → 1`.
* `suscGamma_tendsto_log_div_log_tanh`: a limit of `log F(v) / log (1 / (tanh b - v))` as
  `v ↑ tanh b` is also the limit of `log F(tanh β) / log (1 / (b - β))` as `β ↑ b`. Indeed
  `tanh b - tanh β = q(β) (b - β)` with `q(β) → tanh' b = 1 - tanh² b > 0`, so
  `log (1 / (tanh b - tanh β)) = log (1 / (b - β)) - log q(β)` and the two logarithms have
  ratio tending to `1`.
-/

open Filter Topology

namespace Ising3D

/-- The derivative of `tanh` at `x` is `1 - tanh² x`. -/
theorem suscGamma_hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have he : Real.sinh / Real.cosh = Real.tanh := by
    funext y
    exact (Real.tanh_eq_sinh_div_cosh y).symm
  rw [he] at h
  convert h using 1
  have hc := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- `log (1 / (b - β)) → +∞` as `β ↑ b`. -/
theorem suscGamma_tendsto_log_inv_sub (b : ℝ) :
    Tendsto (fun β ↦ Real.log (1 / (b - β))) (𝓝[<] b) atTop := by
  have hδ : Tendsto (fun β ↦ b - β) (𝓝[<] b) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun β ↦ b - β) (𝓝 b) (𝓝 (b - b)) :=
        (continuous_const.sub continuous_id).tendsto _
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact sub_pos.2 (Set.mem_Iio.1 hβ)
  have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hδ)
  exact this.congr fun β ↦ by simp only [Function.comp, one_div]

/-- **The susceptibility exponent is at least `1`.** If `log χ(β) / log (1 / (β_c - β))` tends
to `L` as `β ↑ β_c`, then `1 ≤ L`. This follows from the mean-field bound
`χ(β) ≥ 1 / (6 (β_c - β))`. -/
theorem suscGamma_one_le_of_tendsto {L : ℝ}
    (h : Tendsto (fun β ↦ Real.log (susceptibility β) / Real.log (1 / (criticalCoupling - β)))
      (𝓝[<] criticalCoupling) (𝓝 L)) : 1 ≤ L := by
  have hc := criticalCoupling_pos
  have hℓ := suscGamma_tendsto_log_inv_sub criticalCoupling
  have hm : Tendsto (fun β ↦ 1 - Real.log 6 / Real.log (1 / (criticalCoupling - β)))
      (𝓝[<] criticalCoupling) (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hℓ)
  rw [sub_zero] at hm
  refine le_of_tendsto_of_tendsto hm h ?_
  have hlow : max 0 (criticalCoupling - 1 / 2) < criticalCoupling :=
    max_lt hc (by linarith)
  filter_upwards [Ioo_mem_nhdsLT hlow] with β hβ
  have hβ0 : 0 < β := (le_max_left _ _).trans_lt hβ.1
  have hδ0 : 0 < criticalCoupling - β := sub_pos.2 hβ.2
  have hδ1 : criticalCoupling - β < 1 := by
    have := (le_max_right 0 (criticalCoupling - 1 / 2)).trans_lt hβ.1
    linarith
  have hℓ0 : 0 < Real.log (1 / (criticalCoupling - β)) :=
    Real.log_pos (by rw [lt_one_div one_pos hδ0]; simpa using hδ1)
  have hχ := susceptibility_meanField_bound ⟨hβ0, hβ.2⟩
  have hχpos : 0 < susceptibility β := one_pos.trans_le (one_le_susceptibility hβ0.le
    (summable_twoPoint_of_lt_criticalCoupling hβ0.le hβ.2))
  have hlow' : 1 / (6 * (criticalCoupling - β)) ≤ susceptibility β := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hχ hχpos.le
    rw [mul_inv_cancel₀ hχpos.ne'] at this
    linarith
  have hlog : Real.log (1 / (criticalCoupling - β)) - Real.log 6 ≤
      Real.log (susceptibility β) := by
    have e : Real.log (1 / (6 * (criticalCoupling - β))) =
        Real.log (1 / (criticalCoupling - β)) - Real.log 6 := by
      rw [show 1 / (6 * (criticalCoupling - β)) = (1 / (criticalCoupling - β)) / 6 by
          rw [div_div, mul_comm (criticalCoupling - β) 6],
        Real.log_div (by positivity) (by norm_num)]
    rw [← e]
    exact Real.log_le_log (by positivity) hlow'
  show 1 - Real.log 6 / Real.log (1 / (criticalCoupling - β)) ≤
    Real.log (susceptibility β) / Real.log (1 / (criticalCoupling - β))
  rw [one_sub_div hℓ0.ne']
  exact div_le_div_of_nonneg_right hlog hℓ0.le

/-- **Change of variable `v = tanh β` in a log-ratio limit.** If
`log F(v) / log (1 / (tanh b - v))` tends to `L` as `v ↑ tanh b`, then
`log F(tanh β) / log (1 / (b - β))` tends to `L` as `β ↑ b`. -/
theorem suscGamma_tendsto_log_div_log_tanh {F : ℝ → ℝ} {b L : ℝ}
    (h : Tendsto (fun v ↦ Real.log (F v) / Real.log (1 / (Real.tanh b - v)))
      (𝓝[<] (Real.tanh b)) (𝓝 L)) :
    Tendsto (fun β ↦ Real.log (F (Real.tanh β)) / Real.log (1 / (b - β))) (𝓝[<] b) (𝓝 L) := by
  have h1 := h.comp (suscCritical_tendsto_tanh_left b)
  set d : ℝ := 1 - Real.tanh b ^ 2 with hd
  have hd0 : 0 < d := by
    have : Real.tanh b ^ 2 < 1 := by
      have h1 := Real.tanh_lt_one b
      have h2 := Real.neg_one_lt_tanh b
      nlinarith
    linarith
  have hq : Tendsto (slope Real.tanh b) (𝓝[<] b) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.1 (suscGamma_hasDerivAt_tanh b)).mono_left
      (nhdsWithin_mono _ fun _ hy ↦ ne_of_lt hy)
  have hlogq : Tendsto (fun β ↦ Real.log (slope Real.tanh b β)) (𝓝[<] b) (𝓝 (Real.log d)) :=
    ((Real.continuousAt_log hd0.ne').tendsto).comp hq
  have hℓ := suscGamma_tendsto_log_inv_sub b
  -- with `q` the slope of `tanh`: `log (1 / (tanh b - tanh β)) = log (1 / (b - β)) - log q`
  have hC : ∀ β, β < b → Real.log (1 / (Real.tanh b - Real.tanh β)) =
      Real.log (1 / (b - β)) - Real.log (slope Real.tanh b β) := by
    intro β hβ
    have hbβ : 0 < b - β := sub_pos.2 hβ
    have htt : 0 < Real.tanh b - Real.tanh β := sub_pos.2 (suscCritical_tanh_lt_tanh hβ)
    have hs : slope Real.tanh b β = (Real.tanh b - Real.tanh β) / (b - β) := by
      rw [slope_def_field, ← neg_sub (Real.tanh b), ← neg_sub b β, neg_div_neg_eq]
    rw [hs, Real.log_div htt.ne' hbβ.ne', one_div, one_div, Real.log_inv, Real.log_inv]
    ring
  have hCtop : Tendsto (fun β ↦ Real.log (1 / (b - β)) - Real.log (slope Real.tanh b β))
      (𝓝[<] b) atTop := by
    simpa [sub_eq_add_neg] using hℓ.atTop_add hlogq.neg
  have hratio : Tendsto (fun β ↦ (Real.log (1 / (b - β)) - Real.log (slope Real.tanh b β)) /
      Real.log (1 / (b - β))) (𝓝[<] b) (𝓝 1) := by
    have : Tendsto (fun β ↦ 1 - Real.log (slope Real.tanh b β) / Real.log (1 / (b - β)))
        (𝓝[<] b) (𝓝 (1 - 0)) := tendsto_const_nhds.sub (hlogq.div_atTop hℓ)
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hℓ.eventually_gt_atTop 0] with β hβ
    rw [sub_div, div_self hβ.ne']
  have hprod := h1.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hℓ.eventually_gt_atTop 0, hCtop.eventually_gt_atTop 0]
    with β hβ hℓ0 hC0
  simp only [Function.comp]
  rw [hC β hβ] at *
  field_simp

end Ising3D
