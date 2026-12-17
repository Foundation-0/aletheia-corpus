/- Reading edition
Defines the statement that algebraic relations among finitely many complex numbers, with
bounded transcendence data, are cut out by a finite family of integer polynomials of
tower-bounded degree and height.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.G.GaloisTorsionFieldStatements

set_option autoImplicit false
namespace GrowthBounds.Q
open MvPolynomial Siegel2 Siegel2.FrobeniusProjectiveFiltration

def BoundedDefiningEquations : Prop := ∀ (κ ι : Type) [Fintype κ] (S : κ → ℂ) (j : ι → κ) (R : ℕ), ScaleAtLeast65536 R → Fintype.card κ ≤ R →
  AlgebraicIndependent ℚ (S ∘ j) →
  (∀ i, ∃ P : MvPolynomial (Option ι) ℤ, P ≠ 0 ∧ HasPermutationExpansion P R (2 ^ R) ∧ aeval (fun o => S (o.elim i j)) P = 0) →
  ∃ 𝓔 : Finset (MvPolynomial κ ℤ), (∀ f ∈ 𝓔, HasPermutationExpansion f (E 5 R) (2 ^ E 5 R) ∧ aeval S f = 0) ∧
    ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∀ f : MvPolynomial κ ℤ, aeval S f = 0 → aeval x f = 0
def ThetaRatioEquationsOfThetaAndDefiningEquations : Prop := uniformHeightOrSubspace.ThetaEquations → BoundedDefiningEquations → ThetaRatioEquationsFromGrowthBounds

end GrowthBounds.Q
