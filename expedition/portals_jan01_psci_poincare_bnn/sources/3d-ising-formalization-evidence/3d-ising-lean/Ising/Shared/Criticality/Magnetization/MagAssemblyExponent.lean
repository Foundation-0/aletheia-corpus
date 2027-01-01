import Ising.Shared.Criticality.Magnetization.MagAssemblyNonExt

/-!
# The magnetization exponent: change of variable `u = e^{-4β}` and the bound `≤ 1/2`

The magnetization exponent is the limit, if it exists, of `log M(β) / log (β - β_c)` as
`β ↓ β_c`. This file contains the two analytic facts that turn a local expansion of `M` in the
variable `u = e^{-4β}`, to the left of `u_c = e^{-4β_c}`, into a statement about this limit.

* `magAssembly_tendsto_log_div_log_exp`: a limit `L` of `log F(u) / log (1 / (e^{-4b} - u))` as
  `u ↑ e^{-4b}` gives the limit `-L` of `log F(e^{-4β}) / log (β - b)` as `β ↓ b`. Indeed
  `e^{-4b} - e^{-4β} = q(β) (β - b)` with `q(β) → 4 e^{-4b} > 0`, so
  `log (1 / (e^{-4b} - e^{-4β})) = -(log (β - b) + log q(β))`, and its ratio to `log (β - b)`
  tends to `-1` because `log (β - b) → -∞`.
* `magAssembly_le_half_of_tendsto`: if the limit of `log M(β) / log (β - β_c)` exists, it is at
  most `1/2`. By the mean-field bound `M(β)² ≥ (β - β_c) / β` (`magAssembly_sq_ge`),
  `2 log M(β) ≥ log (β - β_c) - log β`; dividing by `log (β - β_c) < 0` the ratio is at most
  `(1 - log β / log (β - β_c)) / 2 → 1/2`.

Recall that `Real.log x = Real.log |x|` and `Real.log 0 = 0`; no positivity of `F` is assumed
in the first statement, and in the second one the positivity of `M(β)` for `β > β_c` is part
of the mean-field bound.
-/

open Filter Topology

namespace Ising3D

/-- `e^{-4β} ↑ e^{-4b}` as `β ↓ b`. -/
theorem magAssembly_tendsto_exp_nhdsGT (b : ℝ) :
    Tendsto (fun β : ℝ ↦ Real.exp (-4 * β)) (𝓝[>] b) (𝓝[<] (Real.exp (-4 * b))) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hc : Continuous fun β : ℝ ↦ Real.exp (-4 * β) := by fun_prop
    exact (hc.tendsto b).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    exact Real.exp_lt_exp.2 (by linarith [Set.mem_Ioi.1 hβ])

/-- `log (β - b) → -∞` as `β ↓ b`. -/
theorem magAssembly_tendsto_log_sub (b : ℝ) :
    Tendsto (fun β : ℝ ↦ Real.log (β - b)) (𝓝[>] b) atBot := by
  have hδ : Tendsto (fun β : ℝ ↦ β - b) (𝓝[>] b) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun β : ℝ ↦ β - b) (𝓝 b) (𝓝 (b - b)) :=
        (continuous_id.sub continuous_const).tendsto _
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact sub_pos.2 (Set.mem_Ioi.1 hβ)
  exact Real.tendsto_log_nhdsGT_zero.comp hδ

/-- The difference quotient `(e^{-4b} - e^{-4β}) / (β - b)` tends to `4 e^{-4b}` as
`β ↓ b`. -/
theorem magAssembly_tendsto_exp_quotient (b : ℝ) :
    Tendsto (fun β : ℝ ↦ (Real.exp (-4 * b) - Real.exp (-4 * β)) / (β - b)) (𝓝[>] b)
      (𝓝 (4 * Real.exp (-4 * b))) := by
  have hderiv : HasDerivAt (fun β : ℝ ↦ Real.exp (-4 * β)) (-(4 * Real.exp (-4 * b))) b := by
    have h := ((hasDerivAt_id b).const_mul (-4 : ℝ)).exp
    simp only [id_eq, mul_one] at h
    convert h using 1
    ring
  have h := ((hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
    (nhdsWithin_mono _ fun _ hy ↦ (Set.mem_Ioi.1 hy).ne')).neg
  rw [neg_neg] at h
  refine h.congr fun β ↦ ?_
  rw [slope_def_field, ← neg_div, neg_sub]

/-- **Change of variable `u = e^{-4β}` in a log-ratio limit.** If
`log F(u) / log (1 / (e^{-4b} - u))` tends to `L` as `u ↑ e^{-4b}`, then
`log F(e^{-4β}) / log (β - b)` tends to `-L` as `β ↓ b`. -/
theorem magAssembly_tendsto_log_div_log_exp {F : ℝ → ℝ} {b L : ℝ}
    (h : Tendsto (fun u ↦ Real.log (F u) / Real.log (1 / (Real.exp (-4 * b) - u)))
      (𝓝[<] (Real.exp (-4 * b))) (𝓝 L)) :
    Tendsto (fun β ↦ Real.log (F (Real.exp (-4 * β))) / Real.log (β - b)) (𝓝[>] b)
      (𝓝 (-L)) := by
  have h1 := h.comp (magAssembly_tendsto_exp_nhdsGT b)
  have hd0 : 0 < 4 * Real.exp (-4 * b) := by positivity
  have hlogq : Tendsto
      (fun β : ℝ ↦ Real.log ((Real.exp (-4 * b) - Real.exp (-4 * β)) / (β - b))) (𝓝[>] b)
      (𝓝 (Real.log (4 * Real.exp (-4 * b)))) :=
    ((Real.continuousAt_log hd0.ne').tendsto).comp (magAssembly_tendsto_exp_quotient b)
  have hℓ := magAssembly_tendsto_log_sub b
  -- `log (1 / (e^{-4b} - e^{-4β})) = -(log (β - b) + log q(β))`
  have hC : ∀ β, b < β → Real.log (1 / (Real.exp (-4 * b) - Real.exp (-4 * β))) =
      -(Real.log (β - b) +
        Real.log ((Real.exp (-4 * b) - Real.exp (-4 * β)) / (β - b))) := by
    intro β hβ
    have hbβ : 0 < β - b := sub_pos.2 hβ
    have hee : 0 < Real.exp (-4 * b) - Real.exp (-4 * β) :=
      sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
    rw [Real.log_div hee.ne' hbβ.ne', one_div, Real.log_inv]
    ring
  have hCbot : Tendsto (fun β : ℝ ↦ Real.log (β - b) +
      Real.log ((Real.exp (-4 * b) - Real.exp (-4 * β)) / (β - b))) (𝓝[>] b) atBot :=
    hℓ.atBot_add hlogq
  have hratio : Tendsto (fun β : ℝ ↦ -(Real.log (β - b) +
      Real.log ((Real.exp (-4 * b) - Real.exp (-4 * β)) / (β - b))) / Real.log (β - b))
      (𝓝[>] b) (𝓝 (-1)) := by
    have hthis : Tendsto (fun β : ℝ ↦ -(1 +
        Real.log ((Real.exp (-4 * b) - Real.exp (-4 * β)) / (β - b)) / Real.log (β - b)))
        (𝓝[>] b) (𝓝 (-(1 + 0))) :=
      (tendsto_const_nhds.add (hlogq.div_atBot hℓ)).neg
    rw [add_zero] at hthis
    refine hthis.congr' ?_
    filter_upwards [hℓ.eventually_lt_atBot 0] with β hβ
    rw [neg_div, add_div, div_self hβ.ne]
  have hprod := h1.mul hratio
  rw [mul_neg_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hCbot.eventually_lt_atBot 0] with β hβ hC0
  simp only [Function.comp]
  rw [hC β hβ]
  exact div_mul_div_cancel₀ (neg_pos.2 hC0).ne'

/-- **The magnetization exponent is at most `1/2`.** If `log M(β) / log (β - β_c)` tends to
`L` as `β ↓ β_c`, then `L ≤ 1/2`. This follows from the mean-field bound
`M(β)² ≥ (β - β_c) / β`. -/
theorem magAssembly_le_half_of_tendsto {L : ℝ}
    (h : Tendsto (fun β : ℝ ↦
        Real.log (spontaneousMagnetization β) / Real.log (β - criticalCoupling))
      (𝓝[>] criticalCoupling) (𝓝 L)) : L ≤ 1 / 2 := by
  have hc := criticalCoupling_pos
  have hℓ := magAssembly_tendsto_log_sub criticalCoupling
  have hlogβ : Tendsto (fun β : ℝ ↦ Real.log β) (𝓝[>] criticalCoupling)
      (𝓝 (Real.log criticalCoupling)) :=
    ((Real.continuousAt_log hc.ne').tendsto).mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun β : ℝ ↦ (1 - Real.log β / Real.log (β - criticalCoupling)) / 2)
      (𝓝[>] criticalCoupling) (𝓝 ((1 - 0) / 2)) :=
    (tendsto_const_nhds.sub (hlogβ.div_atBot hℓ)).div_const 2
  rw [sub_zero] at hm
  refine le_of_tendsto_of_tendsto h hm ?_
  filter_upwards [self_mem_nhdsWithin, hℓ.eventually_lt_atBot 0] with β hβ hℓ0
  have hβ' : criticalCoupling < β := hβ
  have hβ0 : 0 < β := hc.trans hβ'
  have hpos : 0 < (β - criticalCoupling) / β := div_pos (sub_pos.2 hβ') hβ0
  have hlog : Real.log (β - criticalCoupling) - Real.log β ≤
      2 * Real.log (spontaneousMagnetization β) := by
    have h1 := Real.log_le_log hpos (magAssembly_sq_ge hβ')
    rwa [Real.log_div (sub_pos.2 hβ').ne' hβ0.ne', Real.log_pow, Nat.cast_ofNat] at h1
  show Real.log (spontaneousMagnetization β) / Real.log (β - criticalCoupling) ≤
    (1 - Real.log β / Real.log (β - criticalCoupling)) / 2
  rw [div_le_iff_of_neg hℓ0]
  have e : (1 - Real.log β / Real.log (β - criticalCoupling)) / 2 *
      Real.log (β - criticalCoupling) =
      (Real.log (β - criticalCoupling) - Real.log β) / 2 := by
    have hne : Real.log (β - criticalCoupling) ≠ 0 := hℓ0.ne
    field_simp
  rw [e]
  linarith

end Ising3D
