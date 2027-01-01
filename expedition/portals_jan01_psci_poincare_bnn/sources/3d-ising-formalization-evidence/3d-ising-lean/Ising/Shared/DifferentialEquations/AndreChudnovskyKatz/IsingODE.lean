import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.IsingDefs
import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.IsingMinimal
import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.IsingGSeries
import Ising.Shared.Analyticity.Pressure.Corollaries
import Ising.Shared.DifferentialEquations.Frobenius.Asymp

/-!
# The isotropic germ at `t_c`: algebraicity, local expansion, rational dimensions

Instances of the core lemma `ack_ising_hasRationalLocalExpansion` for the isotropic
high-temperature series `p`, and the arithmetic of the bootstrap exponents:

* `ack_ising_isAlgebraic_criticalT` — under `H-sing_L`, if `p` is D-finite then `t_c` is
  algebraic (contrapositive of `isotropicSeries_not_isDFinite_of_hSingL_of_transcendental`);
* `ack_ising_isotropic_expansion` — every real-analytic continuation of `p` along `[0, a)`,
  `a > 0`, has a rational local expansion to the left of `a` if `p` is D-finite;
* `ack_ising_exists_continuation_reducedPressure` — the reduced pressure, replaced by the sum
  of the series near `0`, is such a continuation along `[0, t_c)` (Ott's theorem);
* `ack_ising_reducedPressure_expansion` — hence the reduced pressure has a rational local
  expansion to the left of `t_c` if `p` is D-finite and `t_c > 0`;
* `ack_ising_rational_dimensions` — if `3/(3 - Δ)` is rational and `Δ < 3/2`, then `Δ`,
  `(3 - 2Δ)/(3 - Δ)` and `1/(3 - Δ)` are rational;
* `ack_ising_hyperscaling_exponent_rational` — under B4, a rational local expansion of the
  reduced pressure at `t_c` forces `3/(3 - Δ)` to be rational (H1c, then H1a).
-/

open Polynomial Filter Topology

namespace Ising3D

/-- Under `H-sing_L`, if the isotropic series is D-finite then `t_c = tanh² K_c` is
algebraic. -/
theorem ack_ising_isAlgebraic_criticalT (hsing : HSingL)
    (hD : IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)) :
    IsAlgebraic ℚ criticalT := by
  by_contra hT
  exact isotropicSeries_not_isDFinite_of_hSingL_of_transcendental hsing hT hD

/-- If the isotropic series `p` is D-finite, every real-analytic continuation `g` of `p` along
`[0, a)`, `a > 0`, has a rational local expansion to the left of `a`. -/
theorem ack_ising_isotropic_expansion {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : AnalyticOnNhd ℝ g (Set.Ico 0 a))
    (hgerm : ∀ᶠ t in 𝓝 (0 : ℝ),
      g t = ∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * t ^ n)
    (hD : IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)) :
    HasRationalLocalExpansion g a := by
  have hgerm' : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ
      fun n ↦ ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)) 0 :=
    hasFPowerSeriesOnBall_isotropic_real.hasFPowerSeriesAt.congr
      (hgerm.mono fun t ht ↦ ht.symm)
  exact ack_ising_hasRationalLocalExpansion isotropicSeries ack_ising_gseries_isotropicSeries
    hD a ha g hg hgerm'

/-- **Ott's theorem as a continuation statement.** There is a function, real-analytic near
`[0, t_c)`, whose germ at `0` is the isotropic series and which is the reduced physical
pressure on `(0, ∞)`. -/
theorem ack_ising_exists_continuation_reducedPressure :
    ∃ g : ℝ → ℝ, AnalyticOnNhd ℝ g (Set.Ico 0 criticalT) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        g t = ∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * t ^ n) ∧
      ∀ t : ℝ, 0 < t → g t = reducedPressure t := by
  set S : ℝ → ℝ :=
    fun t ↦ ∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * t ^ n
  set g : ℝ → ℝ := fun t ↦ if t < 1 / 200 then S t else reducedPressure t
  have hgS : ∀ t : ℝ, t < 1 / 200 → g t = S t := fun t ht ↦ by
    simp only [g, ht, ↓reduceIte]
  have hgR : ∀ t : ℝ, 0 < t → g t = reducedPressure t := by
    intro t ht
    by_cases h : t < 1 / 200
    · rw [hgS t h]
      exact (reducedPressure_eq_series t ht.le (by linarith)).symm
    · simp only [g, h, ↓reduceIte]
  have hgS_nhds : ∀ t₀ : ℝ, t₀ < 1 / 200 → S =ᶠ[𝓝 t₀] g := fun t₀ h ↦ by
    filter_upwards [Iio_mem_nhds h] with t ht using (hgS t ht).symm
  have hgR_nhds : ∀ t₀ : ℝ, 0 < t₀ → reducedPressure =ᶠ[𝓝 t₀] g := fun t₀ h ↦ by
    filter_upwards [Ioi_mem_nhds h] with t ht using (hgR t ht).symm
  refine ⟨g, fun t ht ↦ ?_, ?_, hgR⟩
  · by_cases h : t < 1 / 200
    · exact (analyticAt_isotropic_real (by rw [abs_of_nonneg ht.1]; exact h)).congr
        (hgS_nhds t h)
    · have ht0 : 0 < t := by linarith [not_lt.mp h]
      exact (ott_analyticOnNhd_reducedPressure t ⟨ht0, ht.2⟩).congr (hgR_nhds t ht0)
  · filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 200)] with t ht using hgS t ht

/-- If the isotropic series is D-finite and `t_c > 0`, the reduced physical pressure has a
rational local expansion to the left of `t_c`. -/
theorem ack_ising_reducedPressure_expansion (ht : 0 < criticalT)
    (hD : IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)) :
    HasRationalLocalExpansion reducedPressure criticalT := by
  obtain ⟨g, hg, hgerm, hgR⟩ := ack_ising_exists_continuation_reducedPressure
  refine ack_ising_hasRationalLocalExpansion_congr ?_ (ack_ising_isotropic_expansion ht hg hgerm hD)
  filter_upwards [Ioo_mem_nhdsLT ht] with t ht'
  exact (hgR t ht'.1).symm

/-- **Exact arithmetic of the bootstrap exponents.** If `2 - α = 3/(3 - Δ)` is rational and
`Δ < 3/2`, then `Δ`, `α = (3 - 2Δ)/(3 - Δ)` and `ν = 1/(3 - Δ)` are rational. -/
theorem ack_ising_rational_dimensions (Δ : ℝ) (hΔ : Δ < 3 / 2) (r : ℚ)
    (hr : (r : ℝ) = 3 / (3 - Δ)) :
    (∃ x : ℚ, (x : ℝ) = Δ) ∧ (∃ x : ℚ, (x : ℝ) = (3 - 2 * Δ) / (3 - Δ)) ∧
      ∃ x : ℚ, (x : ℝ) = 1 / (3 - Δ) := by
  have h3 : (3 : ℝ) - Δ ≠ 0 := by linarith
  have hr0 : (r : ℝ) ≠ 0 := by
    rw [hr]
    exact div_ne_zero (by norm_num) h3
  refine ⟨⟨3 - 3 / r, ?_⟩, ⟨2 - r, ?_⟩, ⟨r / 3, ?_⟩⟩
  · push_cast
    rw [hr]
    field_simp
    ring
  · push_cast
    rw [hr]
    field_simp
    ring
  · push_cast
    rw [hr]
    field_simp

/-- Under B4, a rational local expansion of the reduced pressure to the left of `t_c` forces
the exponent `2 - α = 3/(3 - Δ)` of the singular part to be rational. -/
theorem ack_ising_hyperscaling_exponent_rational (Δ : ℝ) (hB4 : HyperscalingForm Δ)
    (hexp : HasRationalLocalExpansion reducedPressure criticalT) :
    ∃ r : ℚ, (r : ℝ) = 3 / (3 - Δ) := by
  obtain ⟨g, A, hg, hA, hlim⟩ := hB4
  exact frob_rat_exponent_of_tendsto (fun t ↦ reducedPressure t - g t) criticalT (3 / (3 - Δ)) A
    (hasRationalLocalExpansion_sub_analyticAt hexp hg) hA hlim

end Ising3D
