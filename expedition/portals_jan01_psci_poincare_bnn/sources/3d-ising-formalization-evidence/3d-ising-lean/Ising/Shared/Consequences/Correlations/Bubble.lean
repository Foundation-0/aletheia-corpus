import Ising.Shared.Criticality.BubbleDivergence.Main
import Ising.Shared.Consequences.Correlations.TShell

/-!
# The Gaussian lower bound implies energy divergence: statement C56 of `Challenge_full.lean`

By bubble divergence at criticality (`bubble_not_summable_criticalCoupling`), a lower bound
`⟨ε₀ ; ε_x⟩ ≥ c G(x)²` with `c > 0` makes the energy correlations non-summable: if they were
summable, so would be `c G²` (which is nonnegative), hence `G²`.
-/

open Filter Topology

namespace Ising3D

/-- **C56** (§3.1 "Gaussian shortcut"; §3.3 "the `κ = 0` statement stands"): a lower bound
`⟨ε₀ ; ε_x⟩ ≥ c G(x)²` at `β_c` implies `(EE∞)`. -/
theorem energyDivergence_of_gaussian_lower_bound
    (h : ∃ c : ℝ, 0 < c ∧ ∀ x : Site,
      c * twoPoint criticalCoupling x ^ 2 ≤ energyCov criticalCoupling 0 x) :
    EnergyDivergence := by
  obtain ⟨c, hc, hle⟩ := h
  unfold EnergyDivergence
  intro hsum
  have h1 : Summable fun x : Site ↦ c * twoPoint criticalCoupling x ^ 2 :=
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg hc.le (sq_nonneg _)) hle hsum
  exact bubble_not_summable_criticalCoupling ((summable_mul_left_iff hc.ne').1 h1)

end Ising3D
