import Foundations.Extendible
import Foundations.Reversal

namespace UniversalDet.Foundations
open Search.Code

/-- The single projection theorem at supercompacts would suffice for
the two disjunctions at the original extendible heights. -/
theorem neeman_of_supercompact_projection
    (p : ∀ M : Z, ModelsZFC M → ∀ δ : Ord, SupercompactIn M δ → OneSide M δ) :
    NeemanAtExtendibles :=
  neeman_of_one_side fun M m δ e => p M m δ (supercompact_of_extendible m.1 e)

end UniversalDet.Foundations
