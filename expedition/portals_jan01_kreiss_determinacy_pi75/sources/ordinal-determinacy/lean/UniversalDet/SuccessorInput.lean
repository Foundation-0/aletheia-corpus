import UniversalDet.SuccessorLedger

/-! Explicit manuscript premises used by the successor theorem. -/
namespace UniversalDet.Successor
open Search.Code

def Literature (N : Z → Expanded) (L : Language) :=
  ∀ W : Z, ModelsZFC W → (W : Set Z).Countable → UnboundedExtendibles W →
    Berkeley W N L ∧ ComparisonInput W N ∧ ApproxInput W N

end UniversalDet.Successor
