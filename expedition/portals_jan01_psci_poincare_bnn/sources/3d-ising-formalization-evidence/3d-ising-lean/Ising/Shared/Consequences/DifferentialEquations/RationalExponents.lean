import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.IsingODE

/-!
# Rational local exponents at `t_c` for a D-finite isotropic series: statements C35, C59, C60

The isotropic high-temperature series `p` is a G-series (`ack_ising_gseries_isotropicSeries`).
If it is D-finite, its minimal annihilator over `ℚ[t]` is regular singular at every point with
rational exponents (the André–Chudnovsky–Katz theorem, `ack_rat`), so every real-analytic
continuation of `p` along `[0, t_c)` has, to the left of `t_c`, a finite expansion
`Σ (t_c - t)^λ log^k(t_c - t) h_{λ,k}(t)` with rational `λ`
(`hasRationalLocalExpansion_of_regularSingular`, through the core lemma
`ack_ising_hasRationalLocalExpansion`).

* **C35** `dfinite_critical_algebraic_and_rational_exponents`: the conditional isotropic
  theorem D2/D8 (the hypothesis `hphys` is not used);
* **C59** `bootstrap_dfinite_rational_exponents`: the same for the physical reduced pressure
  under the bootstrap hypotheses B1–B3 (`H-sing_L` from C58, the continuation from Ott's
  theorem);
* **C60** `bootstrap_dfinite_rational_dimensions`: under B4 the exponent `3/(3 - Δ_ε)` is the
  leading exponent of the reduced pressure minus an analytic function, hence rational
  (`frob_rat_exponent_of_tendsto`), and so are `Δ_ε`, `α` and `ν`.
-/

open Filter Topology

namespace Ising3D

set_option linter.unusedVariables false in
/-- **C35** (Theorem D2/D8). Assume ISI-4/Ott (the physical `ψ` on `[0, t_c)` is the analytic
continuation `g` of the high-temperature germ) and `H-sing_L`. If `p` is D-finite in `t`, then
`t_c = tanh² K_c` is algebraic and every local exponent of `p` at `t_c` is rational, with
finitely many log powers. -/
theorem dfinite_critical_algebraic_and_rational_exponents (g : ℝ → ℝ)
    (hg : AnalyticOnNhd ℝ g (Set.Ico 0 criticalT))
    (hgerm : ∀ᶠ t in 𝓝 (0 : ℝ),
      g t = ∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * t ^ n)
    (hphys : ∀ K ∈ Set.Ico 0 criticalCoupling,
      isoPressure K =
        Real.log 2 - 3 / 2 * Real.log (1 - Real.tanh K ^ 2) + g (Real.tanh K ^ 2))
    (hsing : HSingL) (hD : IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)) :
    IsAlgebraic ℚ criticalT ∧ HasRationalLocalExpansion g criticalT :=
  ⟨ack_ising_isAlgebraic_criticalT hsing hD,
    ack_ising_isotropic_expansion (criticalT_pos_of_hSingL hsing) hg hgerm hD⟩

/-- **C59** (Theorem HB (ii)): under B1–B3, if `p` is D-finite in `t`, then `tanh² K_c` is
algebraic and every local exponent of the physical branch at `t_c` is rational. -/
theorem bootstrap_dfinite_rational_exponents (Δ a : ℝ) (hΔ : Δ < 3 / 2) (ha : a ≠ 0)
    (hB : BlockEnergyScaling Δ a)
    (hD : IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)) :
    IsAlgebraic ℚ criticalT ∧ HasRationalLocalExpansion reducedPressure criticalT :=
  have hsing : HSingL := (bootstrap_energyDivergence Δ a hΔ ha hB).2.2
  ⟨ack_ising_isAlgebraic_criticalT hsing hD,
    ack_ising_reducedPressure_expansion (criticalT_pos_of_hSingL hsing) hD⟩

/-- **C60** (Theorem HB (iii)): under B1–B3 and B4, `2 - α = 3ν = 3/(3 - Δ_ε)` is a local
exponent at `t_c`, so if `p` is D-finite then `Δ_ε`, `α = (3 - 2Δ_ε)/(3 - Δ_ε)` and
`ν = 1/(3 - Δ_ε)` are rational. -/
theorem bootstrap_dfinite_rational_dimensions (Δ a : ℝ) (hΔ : Δ < 3 / 2) (ha : a ≠ 0)
    (hB : BlockEnergyScaling Δ a) (hB4 : HyperscalingForm Δ)
    (hD : IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)) :
    (∃ x : ℚ, (x : ℝ) = Δ) ∧ (∃ x : ℚ, (x : ℝ) = (3 - 2 * Δ) / (3 - Δ)) ∧
      ∃ x : ℚ, (x : ℝ) = 1 / (3 - Δ) := by
  obtain ⟨r, hr⟩ := ack_ising_hyperscaling_exponent_rational Δ hB4
    (bootstrap_dfinite_rational_exponents Δ a hΔ ha hB hD).2
  exact ack_ising_rational_dimensions Δ hΔ r hr

end Ising3D
