import Verification.Statements.PaperI.PressureSeries

noncomputable section

namespace Ising3D

/-! ## Spins -/

section
noncomputable section
open Filter Topology

/-- The spin at `x` in the configuration whose set of minus spins is `S`. -/
def spin {α : Type*} [DecidableEq α] (S : Finset α) (x : α) : ℝ := if x ∈ S then -1 else 1

end

end

end Ising3D
