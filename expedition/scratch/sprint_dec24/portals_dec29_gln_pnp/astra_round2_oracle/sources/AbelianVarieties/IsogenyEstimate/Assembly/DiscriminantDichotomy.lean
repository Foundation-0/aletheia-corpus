import Mathlib
import AbelianVarieties.IsogenyEstimate.Assembly.InertiaDescent
import AbelianVarieties.IsogenyEstimate.Assembly.DiscriminantValuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.F

theorem F2_holds : F2 := by
  intro F _ _ lam L _ _ _ ι
  exact ⟨DiscriminantValuationBound.part_one F lam L ι, DiscriminantValuationBound.part_two F lam⟩

end IsogenyEstimate.F
