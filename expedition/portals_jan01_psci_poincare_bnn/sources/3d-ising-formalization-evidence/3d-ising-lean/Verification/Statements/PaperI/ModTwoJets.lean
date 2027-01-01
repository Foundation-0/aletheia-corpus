import Verification.Statements.PaperI.HasseDerivatives

noncomputable section

namespace Ising3D

/-! ## Jets in characteristic two -/

section
noncomputable section
open PowerSeries

/-- Normalised jets `∂^{[j]} f / f ∈ F₂((z))` of a power series. -/
def modTwoJet (f : (ZMod 2)⟦X⟧) (j : ℕ) : LaurentSeries (ZMod 2) :=
  ((hasseObsDeriv j f : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) / (f : LaurentSeries (ZMod 2))

end

end

end Ising3D
