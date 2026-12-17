/- Reading edition
Defines bounded integer projections making coordinates algebraically independent with
generators integral over them, and statements producing bounded monic irreducible
annihilating polynomials and bounded primitive elements.
-/

import P.SpecialPoints.E.EffectiveModelAndReductionSpecs

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M
open PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds Matrix MvPolynomial

structure BoundedNoetherProjection {T : AuxiliaryBounds} (m : T.termModel) (R : ℕ) {r : ℕ} (π : Matrix (Fin r) m.κ ℤ) (x : Fin r → T.R) : Prop where
  sz : ∀ b i, |π b i| ≤ R
  eq : x = π.map (Int.cast : ℤ → T.R) *ᵥ m.z
  ind : AlgebraicIndependent AlgNumbers x
  int : ∀ i, IsIntegral (Algebra.adjoin AlgNumbers (Set.range x)) (m.z i)
variable (F : ℕ → ℕ)
def BoundedIntegralDependence : Prop := ForAllBoundedModels fun T m R => ∀ r (π : Matrix (Fin r) m.κ ℤ) x, r ≤ R → BoundedNoetherProjection m R π x → ∀ f ξ, GeneralPosition2 ξ → firstRadius ℂ R (hCrossIntegral m ξ) (T.ev ξ f) →
  ∃ Q : Polynomial (MvPolynomial (Fin r) AlgNumbers), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ F R ∧ (∀ i, productCoeff (F R) (Q.coeff i)) ∧
    Q.eval₂ (aeval x : _ →ₐ[AlgNumbers] T.R) f = 0
def BoundedNoetherProjectionAndPrimitiveElement : Prop := ForAllBoundedModels fun T m R => ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (x : _) (s : m.κ → ℤ), BoundedNoetherProjection m (F R) π x ∧ ∀ i, |s i| ≤ F R ∧
  let A := Algebra.adjoin AlgNumbers (Set.range x)
  Polynomial.aeval (∑ i, s i • m.z i) (minpoly A (∑ i, s i • m.z i)).derivative * m.z i ∈ Algebra.adjoin A {∑ i, s i • m.z i}

end PureShimuraBounds2.M
