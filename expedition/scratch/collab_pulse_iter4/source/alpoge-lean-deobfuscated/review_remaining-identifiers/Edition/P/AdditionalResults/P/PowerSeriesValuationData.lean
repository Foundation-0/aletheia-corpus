/- Reading edition
Defines multivariate power series, coefficientwise valuation bounds for series and
polynomials, the linear part matrix of a series family, and a structure recording
discriminant-type valuation hypotheses.
-/

import P.AdditionalResults.H.HeightReductionStatementsForMaps
import P.AdditionalResults.D.DerivationBoundsAndWronskianTransforms
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupportingContext.HeightAndValuationLemmas
open SupplementaryConditions MvPolynomial Module BoundContext
noncomputable section
variable {ν : ℕ} {L : Type} [Field L] (O : ValuationSubring L)

abbrev PowerSeries2 (ν : ℕ) (L : Type) : Type := MvPowerSeries (Fin ν) L
def Control (K : ℕ) (p : PowerSeries2 ν L) (t : O.ValueGroup) : Prop := ∀ α : Fin ν →₀ ℕ, α.degree ≤ K → O.valuation (p.coeff α) ≤ t
def HasCoeffValuationBound (P : ProjPolynomial L ν) (t : O.ValueGroup) : Prop := ∀ α, O.valuation (P.coeff α) ≤ t
def constantLinearCoeffMatrix (ξ : Fin (ν + 1) → PowerSeries2 ν L) : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L :=
  .of fun a => Fin.cons ((ξ a).coeff 0) fun i => (ξ a).coeff (Finsupp.single i 1)
structure IsNormalizedPowerSeriesFrame (Φ : Fin (ν + 1) → ProjPolynomial L ν) (K j : ℕ) (e : O.ValueGroup) (ξ : Fin (ν + 1) → PowerSeries2 ν L) (β : L) : Prop where
  ne : (constantLinearCoeffMatrix ξ).det ≠ 0
  betaNeZero : β ≠ 0
  int : ∀ a, Control O K (ξ a) 1
  phi : ∀ a, Control O K (aeval ξ (Φ a)) (O.valuation β)
  one_le : 1 ≤ e
  equalityExponent : ∀ a, HasCoeffValuationBound O (C β⁻¹ * Φ a) e
  high : ∀ (P : ProjPolynomial L ν) (n : ℕ), HasCoeffValuationBound O P (e ^ n) → ∀ α : Fin ν →₀ ℕ, n * j < α.degree → α.degree ≤ K →
    O.valuation ((aeval ξ P).coeff α) ≤ 1
  dual : ∀ (a : Fin (ν + 1)) (α : Fin ν →₀ ℕ), j < α.degree → α.degree ≤ K →
    O.valuation (∑ b, (constantLinearCoeffMatrix ξ)⁻¹ a b * (ξ b).coeff α) ≤ 1
section
open Classical
variable {n b : ℕ} (g : Basis (BoundedMultiIndex ν (8 * n + b)) L (homogeneousSubmodule (Fin (ν + 1)) L (8 * n + b)))
def scaledEvaluationCoeffDet (a : ℕ) (ξ : Fin (ν + 1) → PowerSeries2 ν L) (β : L) : L :=
  (Matrix.of fun α γ : BoundedMultiIndex ν (8 * n + b) => β⁻¹ ^ a * (aeval ξ (g α : ProjPolynomial L ν)).coeff γ.1).det
end

end
end SupportingContext.HeightAndValuationLemmas
