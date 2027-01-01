import Verification.Statements.Prelude

noncomputable section

namespace Ising3D

/-! ## Geometric bounds on coefficients -/

section
noncomputable section
open PowerSeries Filter Topology
open scoped Polynomial

/-- `f` has geometrically bounded coefficients, `‖fₙ‖ ≤ C Bⁿ` for some `C` and `B > 0`
(equivalently, `f` has a positive radius of convergence). -/
def artMerGeom (f : ℂ⟦X⟧) : Prop := ∃ C B : ℝ, 0 < B ∧ ∀ n, ‖coeff n f‖ ≤ C * B ^ n

end

end

end Ising3D
