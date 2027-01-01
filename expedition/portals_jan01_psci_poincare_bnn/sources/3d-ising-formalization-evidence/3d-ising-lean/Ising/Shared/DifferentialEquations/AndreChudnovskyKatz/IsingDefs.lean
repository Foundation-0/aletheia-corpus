import Ising.Shared.Foundations.CriticalPoint

/-!
# Hypothesis B4 (hyperscaling form of the singular part): definition

Verbatim from `Challenge_full.lean` (the definition used by the statement C60).
-/

noncomputable section

open Filter Topology

namespace Ising3D

/-- Hypothesis B4, in the following reading: approaching `t_c` from the high-temperature side,
the physical reduced pressure is an analytic function plus a singular part with leading
behaviour `A (t_c - t)^{2 - α}`, `A ≠ 0`, where `2 - α = 3ν = 3/(3 - Δ_ε)`. -/
def HyperscalingForm (Δ : ℝ) : Prop :=
  ∃ (g : ℝ → ℝ) (A : ℝ), AnalyticAt ℝ g criticalT ∧ A ≠ 0 ∧
    Tendsto (fun t : ℝ ↦ (reducedPressure t - g t) / (criticalT - t) ^ (3 / (3 - Δ)))
      (𝓝[<] criticalT) (𝓝 A)

end Ising3D
