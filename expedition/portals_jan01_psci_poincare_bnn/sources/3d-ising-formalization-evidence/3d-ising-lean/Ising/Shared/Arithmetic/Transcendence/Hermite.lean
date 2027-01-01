import Ising.Shared.Arithmetic.Transcendence.HermiteExp
import Ising.Shared.Consequences.DifferentialEquations.Specialization

/-!
# Corollary `aniso:slice` at `q₀ = tanh²(1/10)`

Statements A8–A10 of the audit skeleton for `manuscript/ising_obstructions_combined.tex`, copied
verbatim. Hermite's theorem (A8) is built in `CombHermiteExp.lean` on top of the analytic part of
the Lindemann–Weierstrass theorem in Mathlib; A9 follows from
`(1 + tanh(1/10)) / (1 - tanh(1/10)) = e^{1/5}`, and A10 is the specialisation theorem
`equalTransverse_specialization_no_ADE` at the transcendental point `q₀ = tanh²(1/10)`.
-/

open scoped PowerSeries Polynomial LaurentSeries

namespace Ising3D

/-- **A8 (Hermite, input of Corollary `aniso:slice`).** The number `e` is transcendental over
`ℚ`. (Not in Mathlib at the pinned version; only the analytic part of Lindemann's theorem is.) -/
theorem comb_exp_one_transcendental : Transcendental ℚ (Real.exp 1) :=
  combH_exp_one_transcendental

/-- **A9 (Corollary `aniso:slice`, the point `q₀ = tanh²(1/10)`).** `tanh²(1/10)` is
transcendental and lies below `1/100 < 121/10000`. -/
theorem comb_tanh_sq_transcendental :
    Transcendental ℚ ((Real.tanh (1 / 10) ^ 2 : ℝ) : ℂ) ∧ Real.tanh (1 / 10) ^ 2 < 1 / 100 :=
  ⟨combH_tanh_sq_transcendental, combH_tanh_sq_lt⟩

/-- **A10 (Corollary `aniso:slice` at `q₀ = tanh²(1/10)`).** The specialised series
`Σ_n T_n(tanh²(1/10)) uⁿ` satisfies no algebraic ordinary differential equation over `ℂ(u)`. -/
theorem comb_aniso_slice_tanh (T : ℕ → RatFunc ℚ)
    (hT : ∀ n, ((T n : RatFunc ℚ) : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ¬ SatisfiesADE (PowerSeries.mk fun n ↦
      RatFunc.eval (algebraMap ℚ ℂ) ((Real.tanh (1 / 10) ^ 2 : ℝ) : ℂ) (T n)) :=
  equalTransverse_specialization_no_ADE T hT _ comb_tanh_sq_transcendental.1

end Ising3D
