import Ising.Shared.Foundations.CriticalPoint

/-!
# The direct-bypass premise (DB): definition

Verbatim from `Challenge_full.lean`.
-/

open Filter Topology

namespace Ising3D

/-- The premise (DB) of the direct-bypass theorem, in the following reading: on a punctured
half-disc around `t_c` in the closed upper half-plane there is a holomorphic function that
agrees with the physical reduced pressure on the real axis on both sides of `t_c` (to the left
the continuation of the high-temperature germ, to the right the exact real low-temperature
germ). -/
def DirectBypass : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ (U : Set ℂ) (G : ℂ → ℂ), IsOpen U ∧
    {w : ℂ | 0 < ‖w - criticalT‖ ∧ ‖w - criticalT‖ < ε ∧ 0 ≤ w.im} ⊆ U ∧
    DifferentiableOn ℂ G U ∧
    ∀ t : ℝ, 0 < |t - criticalT| → |t - criticalT| < ε → G t = reducedPressure t

end Ising3D
