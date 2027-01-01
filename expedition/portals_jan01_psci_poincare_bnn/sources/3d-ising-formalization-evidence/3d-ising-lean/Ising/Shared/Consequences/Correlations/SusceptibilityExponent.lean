import Ising.Shared.Criticality.Susceptibility.GammaBound
import Ising.Shared.Consequences.Correlations.SusceptibilityExpansion
import Ising.Shared.DifferentialEquations.Frobenius.Asymp

/-!
# A D-finite susceptibility has a rational exponent `γ ≥ 1`: statement C33

Assume that the susceptibility `χ` is D-finite over `ℂ(v)`, `v = tanh β`.

* By C32 (`susceptibility_dfinite_local_expansion`), to the left of `v_c = tanh β_c` the
  function `χ ∘ artanh` is a finite sum `Σ (v_c - v)^λ log^k(v_c - v) h_{λ,k}(v)` with rational
  exponents `λ` and functions `h_{λ,k}` analytic at `v_c`.
* For a function `F` with such an expansion, `log F(v) / log (1 / (v_c - v))` converges, as
  `v ↑ v_c`, to `-μ` for a rational `μ` (`frob_tendsto_log_div_log`).
* The change of variable `v = tanh β` does not change the limit
  (`suscGamma_tendsto_log_div_log_tanh`), so `γ = lim log χ(β) / log (1 / (β_c - β))` exists
  and equals the rational number `-μ`.
* The mean-field bound `χ(β) ≥ 1 / (6 (β_c - β))`, which does not use D-finiteness, gives
  `γ ≥ 1` (`suscGamma_one_le_of_tendsto`).
-/

open Filter Topology

namespace Ising3D

/-- **C33** (Theorem W1 (c)): if `χ` is D-finite over `ℂ(v)`, then
`γ = lim log χ / log(1/(β_c - β))` exists, is rational and is `≥ 1`. -/
theorem susceptibility_dfinite_gamma_rational (h : SusceptibilityDFinite) :
    ∃ γ : ℚ, 1 ≤ γ ∧
      Tendsto (fun β : ℝ ↦ Real.log (susceptibility β) / Real.log (1 / (criticalCoupling - β)))
        (𝓝[<] criticalCoupling) (𝓝 (γ : ℝ)) := by
  obtain ⟨μ, hμ⟩ := frob_tendsto_log_div_log _ _ (susceptibility_dfinite_local_expansion h)
  have h1 := suscGamma_tendsto_log_div_log_tanh hμ
  simp only [susceptibilityOfTanh_tanh] at h1
  have h2 : Tendsto (fun β : ℝ ↦ Real.log (susceptibility β) /
      Real.log (1 / (criticalCoupling - β))) (𝓝[<] criticalCoupling) (𝓝 (((-μ : ℚ)) : ℝ)) := by
    rw [Rat.cast_neg]; exact h1
  exact ⟨-μ, by exact_mod_cast suscGamma_one_le_of_tendsto h2, h2⟩

end Ising3D
