/- Reading edition
Defines a height estimate from two diagonal restrictions and packages its use with
implicit derivative and point bounds to control parameter heights.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates
import P.Arithmetic.P.PointBoundStageStatements

noncomputable section

open NumberField Module

namespace SmoothHypersurfaces2.Vojta

def DiagonalJacobianHeightBound : Prop := ∀ (b c m p N : ℕ) (ι K : Type) [Fintype ι] [Field K] [NumberField K] (y : ι → K) (τ : Fin p → K)
  (u : Fin c → Fin p → K) (J ξ : Fin c → K) (f : K), c ≤ b → m ≤ b → 0 < N → f ≠ 0 → (∀ a, τ a ≠ 0) →
  (∀ j, ξ j ≠ 0 ∧ J j ≠ 0 ∧ ∀ i, u j i ≠ 0) →
  RestrictsWithDiagonal b (fun _ : Unit => (0 : K)) (fun j (i : Option (Fin p)) => J j ^ m / f / i.elim 1 τ) (fun _ _ => 0) →
  RestrictsWithDiagonal b y (fun j => scaledAndReciprocalFamily ((J j * ξ j) ^ m / f) τ (u j) (ξ j)) (fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹) →
  (∀ O : ValuationSubring K, O.valuation (N : K) = 1 → ∀ i, y i ∈ O) → ∃ a a',
    Height.logHeight (one2 τ) ≤ m * ArithmeticCore.V.placeLogSum J u a a' + finrank ℚ K * (b + 3) ^ 3 * (1 + Real.log N)

structure JacobianHeightIngredients : Prop where
  LocalHeightEstimates2 : DiagonalAbsoluteValueBounds → DiagonalJacobianHeightBound
  FinalHeightAssembly : ArithmeticComputability2 → WordPolynomialBounds → ImplicitDerivativeHeightBound → DiagonalJacobianHeightBound → ArithmeticCore.PointBounds2.ExplicitTangentAndRadicalBounds → JacobianParameterHeightBound

end SmoothHypersurfaces2.Vojta
