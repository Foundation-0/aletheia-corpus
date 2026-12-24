/- Reading edition
Shows from the group action laws on forms that stabilizers admit a Jordan-type
decomposition, by splitting a matrix into components and analysing its action on forms
through derivations.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.L.LinearVectorFieldInvariants
set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties2
theorem stabilizer_jordan_of_action_laws : ActionLaws → StabilizerJordanDecomposition := fun hPrev s N _ k _ _ F Y _ hY => by
  obtain ⟨g, y, Z, hSplitSpec, cm, e⟩ := JordanDecompositionAndDerivations.split Y
  have h0 : matrixAction2 (Matrix.diagonal y + Z) (linearSubst4 g.val F) = 0 := by
    rw [(hPrev s N k F).2.2.2.2.2.2.2.1, ← e, hY, linearSubst4, map_zero]
  have := JordanDecompositionAndDerivations.both y Z hSplitSpec cm (linearSubst4 g.val F) h0
  exact ⟨g, y, Z, hSplitSpec, e, this⟩
end ProjectiveVarieties2
