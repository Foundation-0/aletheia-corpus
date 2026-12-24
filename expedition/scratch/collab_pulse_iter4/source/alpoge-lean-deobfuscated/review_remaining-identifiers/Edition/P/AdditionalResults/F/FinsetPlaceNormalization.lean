/- Reading edition
Defines nondegenerate finite sets, their ratio sets, the logarithmic valuation of a finite
set at a place, and the normalized image of such a set restricted to a smaller field.
-/

import P.AdditionalResults.P.PlacesValuationsAndZeroDensity
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial IntermediateField Filter ArithmeticBackground Pointwise Classical
noncomputable section
variable {κ Φ : Type} [Field κ] [Field Φ] [Algebra κ Φ]


def HasNonzeroElement (a : Finset Φ) : Prop := ∃ x ∈ a, x ≠ 0
def finsetRatios (a : Finset Φ) : Set Φ := embed2 fun x : a => (x : Φ)
def logSupValuation (v : IndexSet κ Φ) (a : Finset Φ) : ℤ := WithZero.log (a.sup v.val)
def normalizedRestriction (v : IndexSet κ Φ) (a : Finset Φ) : Finset (ControlData v) := a.image fun x => reduce2 v (x * v.uniformizer ^ logSupValuation v a)

end
end BoundContext
