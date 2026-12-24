/- Reading edition
Defines when a projective point satisfies no nonzero homogeneous polynomial with
coefficients in a given subfield, and when a polynomial is a product of chosen forms times
coordinate variables.
-/

import P.AdditionalResults.H.HeightReductionStatementsForMaps
import P.AdditionalResults.D.DerivationBoundsAndWronskianTransforms
import P.AdditionalResults.F.FiniteLogJacobianDerivativeBounds
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupportingContext.HeightAndValuationLemmas
open MvPolynomial Module BoundContext SupplementaryConditions
noncomputable section
variable {L : Type} [Field L] {N : ℕ}

def isGenericOverSubfield (E : Subfield L) (z : CoordSpace L N) : Prop :=
  ∀ (G : ProjPolynomial L N) (m : ℕ), G.IsHomogeneous m → (∀ α, G.coeff α ∈ E) → eval z G = 0 → G = 0
def isFormMonomial (Φ : Fin (N + 1) → ProjPolynomial L N) (a b : ℕ) (g : ProjPolynomial L N) : Prop :=
  ∃ (p : Fin a → Fin (N + 1)) (q : Fin b → Fin (N + 1)), g = (∏ i, Φ (p i)) * ∏ i, X (q i)

end
end SupportingContext.HeightAndValuationLemmas
