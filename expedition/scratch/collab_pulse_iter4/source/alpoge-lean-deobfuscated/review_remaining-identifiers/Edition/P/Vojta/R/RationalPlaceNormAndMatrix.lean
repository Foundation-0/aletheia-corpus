/- Reading edition
Defines the real and p-adic absolute values on ℚ indexed by optional primes along with a
filtered rational matrix evaluating selected elements at a given index and place.
-/

import P.Vojta.U.UltraproductSetupCoreDefinitions
import Mathlib

section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.RationalPlaces
open Module StatementData Filter

def admissiblePlaceMatrix {𝒮 : ProductCompatibility} (X : ScaledEmbedding 𝒮) {κ : Type} (Φ :
    Finset X.K) (m : X.K → κ → 𝒮.𝔸.L) (i : ℕ)
    (w : Option Nat.Primes) :
    Φ → κ → ℚ := fun f a => by classical exact if X.admissibleTermAssignment i w f then 𝒮.𝔸.val i (m f a) else 0

def stageFactor (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime :=
      ⟨q.2⟩; Rat.AbsoluteValue.padic q

end ArithmeticCore.V.AbcCriteria.RationalPlaces
