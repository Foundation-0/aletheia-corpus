import Verification.Statements.PaperI.MeromorphicSeries

noncomputable section

namespace Ising3D

/-! ## The pressure over the rationals -/

section
noncomputable section
open PowerSeries Filter Topology
open scoped Polynomial

/-- The rational series `P - log 2 = Σ_{n ≥ 2, n even} (3/n) zⁿ + F`. -/
def artMerPQ : ℚ⟦X⟧ :=
  mk (fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℚ) else 0) + artMerFQ

end

end

end Ising3D
