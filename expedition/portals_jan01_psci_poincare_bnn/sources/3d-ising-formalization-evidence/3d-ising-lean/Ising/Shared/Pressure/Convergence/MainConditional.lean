import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.Corollaries

/-!
# The conditional main theorems

What the library proves about D-finiteness of the isotropic high-temperature series `p(t)`,
`t = tanh² K`, of the three-dimensional Ising model, in one place.

* `isDFinite_isotropicSeries_consequences` — the structure theorem. If `p` is D-finite, then
  the physical reduced pressure is, to the left of `t_c`, a finite sum
  `Σ (t_c - t)^λ log^k(t_c - t) h_{λ,k}(t)` with rational `λ` and `h_{λ,k}` analytic at `t_c`;
  every exponent `θ` visible in a leading singular term `A (t_c - t)^θ`, `A ≠ 0`, of the
  pressure minus an analytic background is rational; and `t_c` is algebraic as soon as the
  high-temperature branch is singular at `t_c`.
* `isotropicSeries_not_isDFinite_of_irrational_exponent` — hence `p` is NOT D-finite if the
  singular part of the free energy at `t_c` has an irrational exponent.
* `isotropicSeries_not_isDFinite_of_hyperscalingForm_irrational` — the same in the form used by
  the scaling hypothesis B4: the exponent is `2 - α = 3 / (3 - Δ_ε)`.

No singularity hypothesis and no transcendence hypothesis enters the first two statements.
The other sufficient conditions proved in the library are
`isotropicSeries_not_isDFinite_of_not_hasRationalLocalExpansion` (`AckCorollaries.lean`),
`isotropicSeries_not_isDFinite_of_hSingL_of_transcendental` and
`isotropicSeries_not_isDFinite_of_energyDivergence_of_transcendental` (`OttCorollaries.lean`),
and `not_dfinite_of_hSingL_of_directBypass` (`ChallengeDirectBypass.lean`).
-/

open Filter Topology

namespace Ising3D

/-- **Irrational exponent ⇒ not D-finite.** Suppose that, to the left of `t_c`, the physical
reduced pressure minus a function `g` analytic at `t_c` behaves like `A (t_c - t)^θ` with
`A ≠ 0`. If `θ` is irrational, then the isotropic high-temperature series is not D-finite. -/
theorem isotropicSeries_not_isDFinite_of_irrational_exponent (g : ℝ → ℝ) (A θ : ℝ)
    (hg : AnalyticAt ℝ g criticalT) (hA : A ≠ 0) (hθ : Irrational θ)
    (hlim : Tendsto (fun t : ℝ ↦ (reducedPressure t - g t) / (criticalT - t) ^ θ)
      (𝓝[<] criticalT) (𝓝 A)) :
    ¬ IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) := by
  intro hD
  have hexp := reducedPressure_hasRationalLocalExpansion_of_isDFinite hD
  obtain ⟨r, hr⟩ := frob_rat_exponent_of_tendsto (fun t ↦ reducedPressure t - g t) criticalT θ A
    (hasRationalLocalExpansion_sub_analyticAt hexp hg) hA hlim
  exact hθ ⟨r, hr⟩

/-- **Hyperscaling form with an irrational exponent ⇒ not D-finite.** Under hypothesis B4
(`HyperscalingForm Δ`: the singular part of the reduced pressure at `t_c` behaves like
`A (t_c - t)^{3/(3 - Δ)}`, `A ≠ 0`), if `2 - α = 3 / (3 - Δ)` is irrational then the isotropic
high-temperature series is not D-finite. -/
theorem isotropicSeries_not_isDFinite_of_hyperscalingForm_irrational (Δ : ℝ)
    (hB4 : HyperscalingForm Δ) (hirr : Irrational (3 / (3 - Δ))) :
    ¬ IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) := by
  obtain ⟨g, A, hg, hA, hlim⟩ := hB4
  exact isotropicSeries_not_isDFinite_of_irrational_exponent g A (3 / (3 - Δ)) hg hA hirr hlim

/-- **Structure theorem for a D-finite solution.** If the isotropic high-temperature series
`p` of the three-dimensional Ising model is D-finite, then:

1. the physical reduced pressure has a rational local expansion to the left of `t_c`;
2. whenever the pressure minus a function analytic at `t_c` behaves like `A (t_c - t)^θ` with
   `A ≠ 0` to the left of `t_c`, the exponent `θ` is rational;
3. if the high-temperature branch is singular at `t_c` (`H-sing_L`), then `t_c = tanh² K_c` is
   an algebraic number. -/
theorem isDFinite_isotropicSeries_consequences
    (hD : IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)) :
    HasRationalLocalExpansion reducedPressure criticalT ∧
      (∀ (g : ℝ → ℝ) (A θ : ℝ), AnalyticAt ℝ g criticalT → A ≠ 0 →
        Tendsto (fun t : ℝ ↦ (reducedPressure t - g t) / (criticalT - t) ^ θ)
          (𝓝[<] criticalT) (𝓝 A) → ∃ r : ℚ, (r : ℝ) = θ) ∧
      (HSingL → IsAlgebraic ℚ criticalT) := by
  have hexp := reducedPressure_hasRationalLocalExpansion_of_isDFinite hD
  refine ⟨hexp, fun g A θ hg hA hlim ↦ ?_, fun hsing ↦ ack_ising_isAlgebraic_criticalT hsing hD⟩
  exact frob_rat_exponent_of_tendsto (fun t ↦ reducedPressure t - g t) criticalT θ A
    (hasRationalLocalExpansion_sub_analyticAt hexp hg) hA hlim

end Ising3D
