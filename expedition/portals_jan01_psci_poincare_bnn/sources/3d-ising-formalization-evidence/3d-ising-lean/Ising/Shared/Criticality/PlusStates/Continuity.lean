import Ising.Shared.Criticality.PlusStates.Main
import Ising.Shared.Criticality.Peierls.Critical

/-!
# Continuity of the spontaneous magnetization at the critical point, conditionally

The spontaneous magnetization is an infimum of the functions `β ↦ adcsPlusMag β M`, each of
which is continuous, so it is upper semicontinuous on `[0, ∞)`; and it is nonnegative. Hence
it tends to `0` at every `β₀ > 0` at which the plus-boundary magnetizations are arbitrarily
small:

* `tendsto_spontaneousMagnetization_zero`: if `β₀ > 0` and
  `∀ δ > 0, ∃ M, adcsPlusMag β₀ M ≤ δ`, then `spontaneousMagnetization β → 0` as `β → β₀`
  (two-sided);
* `spontaneousMagnetization_eq_zero_of_adcsPlusMag`: under the same hypothesis (and `β₀ ≥ 0`)
  `spontaneousMagnetization β₀ = 0`.

At `β₀ = criticalCoupling` the hypothesis is the conclusion of the finite-volume
Aizenman–Duminil-Copin–Sidoravicius theorem (`adcs_plusMag_le_of_pairAvg` of `AdcsMain`, given
its infrared input). The corollaries `tendsto_spontaneousMagnetization_of_adcs`,
`spontaneousMagnetization_criticalCoupling_of_adcs`,
`tendsto_spontaneousMagnetization_nhdsGT_of_adcs` and, in the variable `u = e^{-4β}`,
`tendsto_magnetizationOfActivity_of_adcs` are conditional on that hypothesis only.
-/

open Finset Filter Topology

namespace Ising3D

/-- **Continuity at `β₀` from small plus magnetizations.** If `β₀ > 0` and the plus-boundary
magnetizations at `β₀` are arbitrarily small (`∀ δ > 0, ∃ M, adcsPlusMag β₀ M ≤ δ`), then
`spontaneousMagnetization β → 0` as `β → β₀`, from both sides: near `β₀`,
`0 ≤ spontaneousMagnetization β ≤ adcsPlusMag β M`, and `β ↦ adcsPlusMag β M` is continuous. -/
theorem tendsto_spontaneousMagnetization_zero {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (hA : ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, adcsPlusMag β₀ M ≤ δ) :
    Tendsto spontaneousMagnetization (𝓝 β₀) (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [lt_mem_nhds hβ₀] with β hβ
    exact ha.trans_le (spontaneousMagnetization_nonneg β)
  · obtain ⟨M, hM⟩ := hA (a / 2) (by linarith)
    have hc := (continuous_adcsPlusMag M).tendsto β₀
    have hev := hc.eventually (gt_mem_nhds (show adcsPlusMag β₀ M < a by linarith))
    filter_upwards [hev, lt_mem_nhds hβ₀] with β h1 h2
    exact (spontaneousMagnetization_le_adcsPlusMag h2.le M).trans_lt h1

/-- If `β₀ ≥ 0` and the plus-boundary magnetizations at `β₀` are arbitrarily small
(`∀ δ > 0, ∃ M, adcsPlusMag β₀ M ≤ δ`), then `spontaneousMagnetization β₀ = 0`. -/
theorem spontaneousMagnetization_eq_zero_of_adcsPlusMag {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (hA : ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, adcsPlusMag β₀ M ≤ δ) :
    spontaneousMagnetization β₀ = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    (spontaneousMagnetization_nonneg β₀)
  obtain ⟨M, hM⟩ := hA δ hδ
  linarith [spontaneousMagnetization_le_adcsPlusMag hβ₀ M]

/-! ### At the critical point -/

/-- **`[C]`, two-sided, in the variable `β`.** If the plus-boundary magnetizations at the
critical coupling are arbitrarily small (`∀ δ > 0, ∃ M, adcsPlusMag criticalCoupling M ≤ δ`),
then `spontaneousMagnetization β → 0` as `β → criticalCoupling`. -/
theorem tendsto_spontaneousMagnetization_of_adcs
    (hA : ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, adcsPlusMag criticalCoupling M ≤ δ) :
    Tendsto spontaneousMagnetization (𝓝 criticalCoupling) (𝓝 0) :=
  tendsto_spontaneousMagnetization_zero criticalCoupling_pos hA

/-- **`[C]`, the value at the critical point.** If the plus-boundary magnetizations at the
critical coupling are arbitrarily small, the spontaneous magnetization vanishes there:
`spontaneousMagnetization criticalCoupling = 0`. -/
theorem spontaneousMagnetization_criticalCoupling_of_adcs
    (hA : ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, adcsPlusMag criticalCoupling M ≤ δ) :
    spontaneousMagnetization criticalCoupling = 0 :=
  spontaneousMagnetization_eq_zero_of_adcsPlusMag criticalCoupling_pos.le hA

/-- **`[C]`, from the low-temperature side.** If the plus-boundary magnetizations at the
critical coupling are arbitrarily small, then `spontaneousMagnetization β → 0` as
`β ↓ criticalCoupling`. -/
theorem tendsto_spontaneousMagnetization_nhdsGT_of_adcs
    (hA : ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, adcsPlusMag criticalCoupling M ≤ δ) :
    Tendsto spontaneousMagnetization (𝓝[>] criticalCoupling) (𝓝 0) :=
  (tendsto_spontaneousMagnetization_of_adcs hA).mono_left nhdsWithin_le_nhds

/-- **`[C]`, two-sided, in the variable `u = e^{-4β}`.** If the plus-boundary magnetizations at
the critical coupling are arbitrarily small, then `magnetizationOfActivity u → 0` as
`u → u_c = exp (-4 · criticalCoupling)`. -/
theorem tendsto_magnetizationOfActivity_of_adcs
    (hA : ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, adcsPlusMag criticalCoupling M ≤ δ) :
    Tendsto magnetizationOfActivity (𝓝 (Real.exp (-4 * criticalCoupling))) (𝓝 0) := by
  have hb : Tendsto (fun u : ℝ ↦ -Real.log u / 4) (𝓝 (Real.exp (-4 * criticalCoupling)))
      (𝓝 criticalCoupling) := by
    have hc : ContinuousAt (fun u : ℝ ↦ -Real.log u / 4) (Real.exp (-4 * criticalCoupling)) :=
      ((Real.continuousAt_log (Real.exp_pos _).ne').neg).div_const 4
    have hv : -Real.log (Real.exp (-4 * criticalCoupling)) / 4 = criticalCoupling := by
      rw [Real.log_exp]; ring
    simpa [hv] using hc.tendsto
  exact (tendsto_spontaneousMagnetization_zero criticalCoupling_pos hA).comp hb

end Ising3D
