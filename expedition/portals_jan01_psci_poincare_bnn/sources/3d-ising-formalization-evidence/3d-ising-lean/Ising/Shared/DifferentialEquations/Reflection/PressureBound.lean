import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.IsingODE
import Ising.Shared.LowTemperature.Expansion.Bounds
import Ising.Shared.Analyticity.Pressure.CondPhys
import Ising.Shared.Criticality.Peierls.Critical

/-!
# The reduced pressure to the left of `t_c`: boundedness and analytic gluing

The two Ising inputs of the direct-bypass theorem, besides the rational local expansion of
the reduced pressure `ψ(K) - log 2 + (3/2) log(1 - t)`, `t = tanh² K`, at `t_c`.

* `bypass_abs_reducedPressure_le` — the reduced pressure is bounded on `(0, t_c)`: there
  `0 ≤ K ≤ K_c`, `3K ≤ ψ(K) ≤ 3K + log(1 + e^{-6K}) ≤ 3K + log 2`
  (`three_mul_le_isoPressure`, `isoPressure_le`) and `log(1 - t_c) ≤ log(1 - t) ≤ 0`;
* `bypass_not_hSingL_of_eventuallyEq_left` — a function analytic at `t_c` that agrees with
  the reduced pressure immediately to the left of `t_c` contradicts `H-sing_L`: glued to the
  continuation of the high-temperature germ along `[0, t_c)` given by Ott's theorem
  (`ack_ising_exists_continuation_reducedPressure`), it is analytic near all of `[0, t_c]`
  and has the germ `p` at `0`.
-/

open Filter Topology

namespace Ising3D

/-- The reduced pressure is bounded on `(0, t_c)`: with `K = artanh √t ∈ [0, K_c]`, the bounds
`3K ≤ ψ(K) ≤ 3K + log 2` and `log(1 - t_c) ≤ log(1 - t) ≤ 0` give
`|reducedPressure t| ≤ 3 K_c + 2 log 2 + (3/2) |log(1 - t_c)|`. -/
theorem bypass_abs_reducedPressure_le :
    ∃ B : ℝ, ∀ t : ℝ, 0 < t → t < criticalT → |reducedPressure t| ≤ B := by
  refine ⟨3 * criticalCoupling + 2 * Real.log 2 + 3 / 2 * |Real.log (1 - criticalT)|,
    fun t ht0 ht1 ↦ ?_⟩
  have hc := criticalCoupling_pos
  have htc1 : criticalT < 1 := real_tanh_sq_lt_one _
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hs1 : Real.sqrt t < Real.tanh criticalCoupling := by
    have := Real.sqrt_lt_sqrt ht0.le ht1
    rwa [criticalT, Real.sqrt_sq (real_tanh_pos hc).le] at this
  set K := Real.artanh (Real.sqrt t) with hK
  have hK0 : 0 ≤ K := (Real.artanh_pos ⟨hs0, hs1.trans (Real.tanh_lt_one _)⟩).le
  have hK1 : K ≤ criticalCoupling := by
    have := Real.artanh_lt_artanh (by linarith) (Real.tanh_lt_one _) hs1
    rw [Real.artanh_tanh] at this
    exact this.le
  have hψ1 := three_mul_le_isoPressure K
  have hψ2 := isoPressure_le K
  have hlog2 : Real.log (1 + Real.exp (-6 * K)) ≤ Real.log 2 := by
    refine Real.log_le_log (by positivity) ?_
    have : Real.exp (-6 * K) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl1 : Real.log (1 - t) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hl2 : Real.log (1 - criticalT) ≤ Real.log (1 - t) :=
    Real.log_le_log (by linarith) (by linarith)
  have ha1 := neg_abs_le (Real.log (1 - criticalT))
  rw [reducedPressure, abs_le]
  constructor <;> nlinarith

/-- A function analytic at `t_c` that agrees with the reduced pressure to the left of `t_c`
refutes `H-sing_L`: glued to the analytic continuation of the high-temperature germ along
`[0, t_c)` (Ott's theorem, `ack_ising_exists_continuation_reducedPressure`), it gives a
function analytic near the closed interval `[0, t_c]` whose germ at `0` is `p`. -/
theorem bypass_not_hSingL_of_eventuallyEq_left {f : ℝ → ℝ} (hf : AnalyticAt ℝ f criticalT)
    (heq : ∀ᶠ t in 𝓝[<] criticalT, f t = reducedPressure t) (ht : 0 < criticalT) :
    ¬ HSingL := by
  intro hsing
  obtain ⟨g₀, hg₀, hgerm, hg₀R⟩ := ack_ising_exists_continuation_reducedPressure
  obtain ⟨δ₁, hδ₁, hfan⟩ := Metric.eventually_nhds_iff.1 hf.eventually_analyticAt
  obtain ⟨l, hl, hlsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 heq
  set δ := min δ₁ (min (criticalT - l) criticalT) with hδ
  have hl' : l < criticalT := Set.mem_Iio.1 hl
  have hδ0 : 0 < δ := lt_min hδ₁ (lt_min (by linarith) ht)
  have hδ1 : δ ≤ δ₁ := min_le_left _ _
  have hδ2 : δ ≤ criticalT - l := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ criticalT := (min_le_right _ _).trans (min_le_right _ _)
  set m := criticalT - δ / 2 with hm
  set g : ℝ → ℝ := fun t ↦ if t < m then g₀ t else f t with hg
  refine hsing ⟨g, fun t ht' ↦ ?_, ?_⟩
  · by_cases htm : t < m
    · have hev : g₀ =ᶠ[𝓝 t] g := by
        filter_upwards [Iio_mem_nhds htm] with s hs
        simp only [hg, Set.mem_Iio.1 hs, ↓reduceIte]
      exact (hg₀ t ⟨ht'.1, by linarith⟩).congr hev
    · have hev : f =ᶠ[𝓝 t] g := by
        filter_upwards [Ioo_mem_nhds (show criticalT - δ < t by linarith [not_lt.1 htm])
          (show t < criticalT + δ by linarith [ht'.2])] with s hs
        by_cases hsm : s < m
        · simp only [hg, hsm, ↓reduceIte]
          rw [hg₀R s (by linarith [hs.1])]
          exact hlsub ⟨by linarith [hs.1], by linarith⟩
        · simp only [hg, hsm, ↓reduceIte]
      refine (hfan ?_).congr hev
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [not_lt.1 htm, ht'.2]
  · filter_upwards [hgerm, Iio_mem_nhds (show (0 : ℝ) < m by linarith)] with t h1 h2
    simp only [hg, Set.mem_Iio.1 h2, ↓reduceIte]
    exact h1

end Ising3D
