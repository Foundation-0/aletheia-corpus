/- Reading edition
Defines a uniform statement extracting polynomial roots of rational matrices that have
e-th roots locally at almost all primes, and a uniform exponent statement killing torsion
of r-adic matrices.
-/

import P.PureShimura.A.ArithmeticHypothesesForFrobeniusTori
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open Matrix Polynomial
open Transfer4 (RulePiece queryKey Eqv coordWeight)
open PadicFrobeniusLift (tailComplementSum)
open Top (TriBits)
def polynomialRootOfLocalRoots : Prop := ∀ n, PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition n) (PureShimuraBounds2.Y.affineLineGrading 3) PureShimuraBounds2.Y.Condition fun c => 0 < c ∧ ∀ (δ : SquareMatrix n ℚ) (e N : ℕ), 0 < e → 0 < N → (minpoly ℚ δ).Separable → δ.det ≠ 0 →
  (∀ (l : ℕ) [Fact l.Prime], ¬ l ∣ N → ∃ g : SquareMatrix n ℚ_[l], g ^ e = δ.map Rat.cast) → ∃ P : ℚ[X], aeval δ P ^ e = δ ^ c ∧ IsMultiplicativeOnRoots (minpolyRootSet δ) P
def polynomialRootImplication : Prop := PlaceExistenceHypothesis → VanishingSetReductionBound → ExistsWronskianGaloisScalar → polynomialRootOfLocalRoots
def padicMatrixTorsionExponent : Prop := ∀ (n r : ℕ) [Fact r.Prime], PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition n).conj2 (PureShimuraBounds2.Y.Condition r)) (PureShimuraBounds2.Y.affineLineGrading 2) PureShimuraBounds2.Y.Condition fun c => 0 < c ∧ ∀ (ζ : SquareMatrix n ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1
end PureShimura2.hasTranslationInvariantSize
