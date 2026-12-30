import AbcConjecture.NumberFields.AllDegrees.Laws.CurveStatement
import AbcConjecture.Foundations.Places.FiberBounds.Contact

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

def tauZero (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (ℓ : Nat.Primes) : ℝ :=
  ∑ e ∈ Finset.range (2 * E.RR), (A.B.tauAtE ℓ (Contact.ev 0 (e + 1)) (E.Gam (e + 1))).toReal

end AbcNumberFields.DegreeFree.Laws.CurveB
