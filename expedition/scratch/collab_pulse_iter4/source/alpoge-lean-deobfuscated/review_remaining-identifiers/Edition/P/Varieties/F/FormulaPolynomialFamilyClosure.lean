/- Reading edition
Shows that formula-definable families of complex polynomials contain variables and
constants and are closed under sums and the other listed operations, given the bundled
definability hypotheses.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.C.ClosurePropertiesOfScaledExpansions

set_option autoImplicit false

namespace ProjectiveVarieties2.E
open Complexes.IndexedDefinability modelInput2

theorem polynomial_family_closure_of_formulas : DefinabilityToolkit → PolynomialClosureLaws := fun f =>
  have K := f.toGaloisBasis
  ⟨fun _ _ _ _ v => ⟨fun _ => hasExpansion_X K, fun _ => hasExpansion_C K,
    fun _ _ a b => ⟨hasExpansion_add K a b, isPolynomial_mul K a b, isPolynomial_sub K a b, fun _ => expansion_pow K a, fun _ => definable_eval K v a⟩, fun _ _ => hasExpansion_det K v f.more,
    fun _ _ _ _ t h => ⟨hasExpansion_sum K v t h, expansion_prod K v t h, fun _ => expansion_aeval2 K v t h, fun _ _ _ => expansion_sum_elim K v t h⟩⟩,
  fun _ _ _ _ t _ G n h => ⟨hasLocalProduct_zeroSet K (sort_fin2 K n) t h, fun c hc =>
    expansion_sum_elim K (G' := fun a (u : (Fin (c a) → _) × (Fin (c a) → _)) => jacobianMinor (G a) u.1 u.2) (sort_fin2 K n) t h (expansion_jacobian_minor K (sort_fin2 K n) h f.more hc)⟩⟩

end ProjectiveVarieties2.E
