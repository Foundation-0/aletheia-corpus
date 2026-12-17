/- Reading edition
States two hypotheses, one on valuations of algebraic numbers whose order is controlled
away from a prime, and one asserting compatibility of Galois actions on period data and
representations.
-/

import P.PureShimura.L.LadicLieAlgebraTorsionBoundStatements

set_option autoImplicit false
namespace PureShimura2.HasPermutationExpansion
open PureShimura2.BinaryPolynomial2
def FrobeniusLiftStatement2 : Prop := ∀ (r q : ℕ) (a : ℂ) (O : ValuationSubring ℂ), IsAlgebraic ℚ a → a ≠ 0 → IsFixedByInertia r a → q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → ∃ t : ℤ, O.valuation a = O.valuation (q : ℂ) ^ t
def CongruenceOfGaloisCompatibility : Prop := ∀ (S : Scheme2) (D : Datum2) (g : ℕ) U ρ σ y u (τ : Siegel2.CoordinateFamily g) v, Real D U ρ y τ → (S.C D).GaloisCompatibleData σ y y u →
  Siegel2.GaloisCompatibleData σ τ τ v → Siegel2.CongruentMod 3 (v 3) 1 → CongruenceCompatible U ρ u v
end PureShimura2.HasPermutationExpansion
