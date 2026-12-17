/- Reading edition
States a parametrized integrality and size bound for a determinant of dual derivations at
Galois-conjugate points. Here the integrality multiplier and size depend explicitly on the
field degree and polynomial complexities.
-/

import P.PureShimura.A.AuxiliaryChartAndHeightDecrease

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.H
open MvPolynomial W V K
open BoundedIntegralClosure (AlgebraicIntegers)

def PeriodTranscendenceBound (e c : ℕ) : Prop := ∀ (r Q Q₁ w ν : ℕ) (B : ℝ) (t x : Fin e → ℂ) δ (b : Fin r → ℂ) (F : Subfield ℂ) (E : IntermediateField F ℂ)
  (q : Fin e → MvPolynomial (Fin e) AlgebraicIntegers) (g : ℂ), Dual t δ → F = codeBit_closed t ⊔ .closure (.range b) → (∀ i, firstRadius Q t (b i)) → FiniteDimensional F E →
  IsGalois F E → Module.finrank F E ∣ ν → (∀ j, x j ∈ E ∧ firstRadius Q₁ t (x j) ∧ evalAlgebraic x (q j) ≠ 0 ∧ (q j).totalDegree ≤ Q ∧
    ∀ i, j < i → (q j).degreeOf i = 0) → HeightBoundedAtRoots q x B w g →
    (∀ O, SubdataAndModularForms.isGaussValued t O → ((ν * Q.factorial ^ (r + 1)) ^ (e * w) : ℕ) * (g * (Matrix.of fun i j => δ i (x j)).det ^ w) ∈ O) ∧
      IsMaximalFiber t 2 (Real.exp B * (Q + Q₁ + 2) ^ (c * w)) (g * (Matrix.of fun i j => δ i (x j)).det ^ w)

end PureShimura2.ModelValuationsAndHeights.H
