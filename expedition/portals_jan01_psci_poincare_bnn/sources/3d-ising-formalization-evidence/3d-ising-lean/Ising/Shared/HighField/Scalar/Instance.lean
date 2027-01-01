import Ising.Shared.HighField.Scalar.Main

/-!
# The contraction interface of the global scalar theorem is satisfiable

The uniqueness and stability statements G2 and G3 of `HfScalarMain.lean` assume an abstract
contraction near `z = 0` (`HfScalarInterface`). This file records that those hypotheses are
consistent, by a degenerate instance: `X = ℂ`, `R z u = 0`, `uStar z = 0` and
`c z u = F*_K(z)`. The instance carries no information: for it, G2 reduces to the identity
theorem. The operator of the source project (a contraction on a space of interactions whose
fixed point represents the pressure) is NOT constructed in this library.
-/

namespace Ising3D

/-- **The contraction interface is satisfiable.** For every real `K` the hypotheses of the
interface hold for `X = ℂ`, `R z u = 0`, `c z u = F*_K(z)` and `uStar z = 0`. This shows only
that the hypotheses of G2 and G3 are consistent; the instance is degenerate. -/
theorem hfScalarInterface_degenerate (K : ℝ) :
    HfScalarInterface (X := ℂ) K (fun _ _ ↦ 0) (fun z _ ↦ hfScalar K z) (fun _ ↦ 0) where
  maps_ball _ _ _ _ := by simp
  contraction _ _ _ _ _ _ := by simp
  scalar_lipschitz _ _ u v _ _ := by simp
  star_mem _ _ := by simp
  star_fixed _ _ := rfl
  physical _ _ := rfl

end Ising3D
