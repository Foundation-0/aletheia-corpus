import Ising.Shared.Analyticity.Pressure.LimitZeroFree
import Ising.Shared.Analyticity.Pressure.CondPhys

/-!
# Stage I: from analyticity of the pressure below `β_c` to the hypothesis `hOtt`

`hOtt : AnalyticOnNhd ℝ reducedPressure (Set.Ioo 0 criticalT)` is the hypothesis of the
conditional statements of `OttCondPhys.lean`. This file reduces it

* to analyticity of `isoPressure` at every `β₀ ∈ (0, β_c)`
  (`ottBridge_analyticOnNhd_reducedPressure`, "Reduction I"), and from there
* to the existence of stage-H data (`OttLimitData`, `OttLimitPressure.lean`) at every
  `β₀ ∈ (0, β_c)` (`ottBridge_analyticOnNhd_reducedPressure_of_data`), with three unfolded
  variants on the cubes of side `N · s`:
  `ottBridge_analyticOnNhd_reducedPressure_of_cubes` (values on the real diameter),
  `ottBridge_analyticOnNhd_reducedPressure_of_cube_log` (holomorphic logarithm of the complex
  partition function ratio) and `ottBridge_analyticOnNhd_reducedPressure_of_zeroFree` (the
  complex partition functions of the cubes do not vanish on a fixed disc around `β₀`).
-/

open Filter Topology

namespace Ising3D

/-- For `t ∈ (0, t_c)` the coupling `artanh √t` lies in `(0, β_c)` and has `tanh² = t`. -/
theorem ottBridge_artanh_sqrt_mem {t : ℝ} (ht : t ∈ Set.Ioo 0 criticalT) :
    Real.artanh (Real.sqrt t) ∈ Set.Ioo 0 criticalCoupling ∧
      Real.tanh (Real.artanh (Real.sqrt t)) ^ 2 = t := by
  have hc0 : 0 ≤ Real.tanh criticalCoupling := by
    rcases criticalCoupling_nonneg.eq_or_lt with h0 | h0
    · rw [← h0, Real.tanh_zero]
    · exact (real_tanh_pos h0).le
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
  have hs1 : Real.sqrt t < Real.tanh criticalCoupling := by
    have h := Real.sqrt_lt_sqrt ht.1.le ht.2
    rwa [criticalT, Real.sqrt_sq hc0] at h
  have hs2 : Real.sqrt t < 1 := hs1.trans (Real.tanh_lt_one _)
  have hmem : Real.sqrt t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hs2⟩
  have hlt := (Real.artanh_lt_artanh_iff hmem
    ⟨Real.neg_one_lt_tanh criticalCoupling, Real.tanh_lt_one criticalCoupling⟩).2 hs1
  rw [Real.artanh_tanh] at hlt
  refine ⟨⟨Real.artanh_pos ⟨hs0, hs2⟩, hlt⟩, ?_⟩
  rw [Real.tanh_artanh hmem, Real.sq_sqrt ht.1.le]

/-- **Stage I (Reduction I).** If the isotropic pressure is real-analytic at every coupling
`β₀ ∈ (0, β_c)`, then the reduced pressure is real-analytic on `(0, t_c)`: this is exactly the
hypothesis `hOtt` of `OttCondPhys.lean`. -/
theorem ottBridge_analyticOnNhd_reducedPressure
    (h : ∀ β₀ : ℝ, 0 < β₀ → β₀ < criticalCoupling → AnalyticAt ℝ isoPressure β₀) :
    AnalyticOnNhd ℝ reducedPressure (Set.Ioo 0 criticalT) := by
  intro t ht
  obtain ⟨hK, htK⟩ := ottBridge_artanh_sqrt_mem ht
  have := analyticAt_reducedPressure_tanh_sq hK.1 (h _ hK.1 hK.2)
  rwa [htK] at this

/-- **Stages H + I.** If stage-H data (`OttLimitData`) exist at every coupling
`β₀ ∈ (0, β_c)`, then the reduced pressure is real-analytic on `(0, t_c)` (the hypothesis
`hOtt`). -/
theorem ottBridge_analyticOnNhd_reducedPressure_of_data
    (hdata : ∀ β₀ : ℝ, 0 < β₀ → β₀ < criticalCoupling → OttLimitData β₀) :
    AnalyticOnNhd ℝ reducedPressure (Set.Ioo 0 criticalT) :=
  ottBridge_analyticOnNhd_reducedPressure fun β₀ h0 hc ↦
    ottLimit_analyticAt_isoPressure (hdata β₀ h0 hc)

/-- **Stages H + I, cube form with values on the real diameter.** Suppose that for every
`β₀ ∈ (0, β_c)` there are `ε > 0`, `M₀`, a side length `s ≥ 1` and, for every `N ≥ 1`, a function
`g N : ℂ → ℂ` holomorphic on `|z| < ε`, bounded by `M₀` there, with
`g N h = (log Z_N(β₀ + h) - log Z_N(β₀)) / (N s)³` for real `|h| < ε`, where `Z_N` is the
free-boundary partition function of the cube of side `N · s`. Then `hOtt` holds. -/
theorem ottBridge_analyticOnNhd_reducedPressure_of_cubes
    (hdata : ∀ β₀ : ℝ, 0 < β₀ → β₀ < criticalCoupling →
      ∃ (ε M₀ : ℝ) (s : ℕ) (g : ℕ → ℂ → ℂ), 0 < ε ∧ 1 ≤ s ∧
        (∀ N : ℕ, 1 ≤ N → DifferentiableOn ℂ (g N) (Metric.ball 0 ε)) ∧
        (∀ N : ℕ, 1 ≤ N → ∀ z ∈ Metric.ball (0 : ℂ) ε, ‖g N z‖ ≤ M₀) ∧
        ∀ N : ℕ, 1 ≤ N → ∀ h : ℝ, |h| < ε → g N (h : ℂ) =
          (((Real.log (partitionFn (box ![N * s, N * s, N * s]) (fun _ ↦ β₀ + h) 0) -
            Real.log (partitionFn (box ![N * s, N * s, N * s]) (fun _ ↦ β₀) 0)) /
              ((N * s : ℕ) : ℝ) ^ 3 : ℝ) : ℂ)) :
    AnalyticOnNhd ℝ reducedPressure (Set.Ioo 0 criticalT) := by
  refine ottBridge_analyticOnNhd_reducedPressure_of_data fun β₀ h0 hc ↦ ?_
  obtain ⟨ε, M₀, s, g, hε, hs, hdiff, hbound, hreal⟩ := hdata β₀ h0 hc
  exact ottLimitData_of_cube hε hs g hdiff hbound hreal

/-- **Stages H + I, cube form with a holomorphic logarithm.** Suppose that for every
`β₀ ∈ (0, β_c)` there are `ε > 0`, `M₀`, a side length `s ≥ 1` and, for every `N ≥ 1`, a function
`G N : ℂ → ℂ` holomorphic on `|z| < ε` with `‖G N z‖ ≤ M₀ · (N s)³` and
`exp (G N z) = Z_N(β₀ + z) / Z_N(β₀)` there, where `Z_N` is the complex-coupling partition
function `ottLimitPartitionFn` of the cube of side `N · s`. Then `hOtt` holds. -/
theorem ottBridge_analyticOnNhd_reducedPressure_of_cube_log
    (hdata : ∀ β₀ : ℝ, 0 < β₀ → β₀ < criticalCoupling →
      ∃ (ε M₀ : ℝ) (s : ℕ) (G : ℕ → ℂ → ℂ), 0 < ε ∧ 1 ≤ s ∧
        (∀ N : ℕ, 1 ≤ N → DifferentiableOn ℂ (G N) (Metric.ball 0 ε)) ∧
        (∀ N : ℕ, 1 ≤ N → ∀ z ∈ Metric.ball (0 : ℂ) ε,
          ‖G N z‖ ≤ M₀ * ((N * s : ℕ) : ℝ) ^ 3) ∧
        ∀ N : ℕ, 1 ≤ N → ∀ z ∈ Metric.ball (0 : ℂ) ε, Complex.exp (G N z) =
          ottLimitPartitionFn (box ![N * s, N * s, N * s]) (fun _ ↦ (β₀ : ℂ) + z) 0 /
            ottLimitPartitionFn (box ![N * s, N * s, N * s]) (fun _ ↦ (β₀ : ℂ)) 0) :
    AnalyticOnNhd ℝ reducedPressure (Set.Ioo 0 criticalT) := by
  refine ottBridge_analyticOnNhd_reducedPressure_of_data fun β₀ h0 hc ↦ ?_
  obtain ⟨ε, M₀, s, G, hε, hs, hdiff, hbound, hexp⟩ := hdata β₀ h0 hc
  refine ottLimitData_of_partitionFn_log (M₀ := M₀) hε (ottLimit_tendsto_cube hs) G
    ((eventually_ge_atTop 1).mono hdiff) ?_ ((eventually_ge_atTop 1).mono hexp)
  filter_upwards [eventually_ge_atTop 1] with N hN z hz
  rw [ottLimit_cube_volume]
  exact hbound N hN z hz

/-- **Stages H + I, zero-free form.** Suppose that for every `β₀ ∈ (0, β_c)` there are `ε > 0`
and a side length `s ≥ 1` such that, for every `N ≥ 1`, the complex-coupling partition function
`z ↦ Z_N(β₀ + z)` (`ottLimitPartitionFn`, free boundary, zero field) of the cube of side `N · s`
has no zero in the disc `|z| < ε`. Then `hOtt` holds. -/
theorem ottBridge_analyticOnNhd_reducedPressure_of_zeroFree
    (hzero : ∀ β₀ : ℝ, 0 < β₀ → β₀ < criticalCoupling →
      ∃ (ε : ℝ) (s : ℕ), 0 < ε ∧ 1 ≤ s ∧ ∀ N : ℕ, 1 ≤ N → ∀ z : ℂ, ‖z‖ < ε →
        ottLimitPartitionFn (box ![N * s, N * s, N * s]) (fun _ ↦ (β₀ : ℂ) + z) 0 ≠ 0) :
    AnalyticOnNhd ℝ reducedPressure (Set.Ioo 0 criticalT) := by
  refine ottBridge_analyticOnNhd_reducedPressure_of_data fun β₀ h0 hc ↦ ?_
  obtain ⟨ε, s, hε, hs, hz⟩ := hzero β₀ h0 hc
  refine ottLimitData_of_zeroFree hε (ottLimit_tendsto_cube hs) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN z hzb
  exact hz N hN z (mem_ball_zero_iff.1 hzb)

end Ising3D
