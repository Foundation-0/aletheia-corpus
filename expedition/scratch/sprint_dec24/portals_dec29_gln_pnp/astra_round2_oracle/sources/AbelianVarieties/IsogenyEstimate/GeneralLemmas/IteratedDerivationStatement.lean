import Mathlib
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.G

open MvPolynomial

def G4D : Prop :=
  ∀ (j : ℕ) (i : Fin 5),
    ((⇑(IsogenyEstimate.D ℤ))^[j] (X i)).totalDegree ≤ 1 + 2 * j ∧
      mvNorm ((⇑(IsogenyEstimate.D ℤ))^[j] (X i)) ≤ (100 * (j + 1)) ^ j

end IsogenyEstimate.G
