/- Reading edition
States propositions about bounded-size integer polynomials, including kernel generator
bounds, derivative-nonvanishing relations for non-exceptional tuples, counting of bounded
polynomials, and integral relations under valuation conditions.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.I.IteratedSquaringBounds
import P.AdditionalResults.P.PlaneCanonicalHeightLowerBound
import P.AdditionalResults.P.ProjectiveEndomorphismStatements
import P.AdditionalResults.I.InvariantCurvesOfPlaneEndomorphisms
import P.AdditionalResults.T.ThreeModuleDependencyBundle
import P.AdditionalResults.P.PolarizedDynamicsDivisorsAndOrbits
import P.AdditionalResults.C.ConeDerivationsAndValuationBounds
import P.AdditionalResults.P.PolynomialTaylorBoundsAndJacobianCovers
import P.AdditionalResults.F.FinitePlaceHeightsAndOrbitZeros
import P.AdditionalResults.P.PreperiodicPointsOfHomogeneousMaps
import P.AdditionalResults.P.PlaceReductionForCurveCovers
import P.AdditionalResults.H.HeightReductionStatementsForMaps
import P.AdditionalResults.D.DynamicalHeightAndTorsionBounds
import P.AdditionalResults.S.SupplementaryPolynomialBoundExports
import P.AdditionalResults.G.GenericPointsAndFormMonomials
import P.AdditionalResults.F.FiniteLogJacobianDerivativeBounds
import P.AdditionalResults.H.HeightBoundsForHomogeneousMaps
import P.AdditionalResults.V.ValuedPowerSeriesJetDeterminants
import P.AdditionalResults.S.SpecialisedLogJacobianEstimate
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConsequences.B
open MvPolynomial IntermediateField Module BoundContext ArithmeticBackground SupplementaryConditions SupportingContext.HeightAndValuationLemmas EffectiveAlgebra.Vojta EffectiveAlgebra.Nullstellensatz2 Height
open Fintype (card)
noncomputable section

def BoundedSeminormKernelGenerators : Prop := ∀ (γ ι κ : Type) [Fintype ι] [Fintype κ] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, Bounded2 g (Y i)) → (∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), HasCommonZeroAt Y c → ¬ AlgebraicIndependent ℚ c) →
  ∃ μ : MvPolynomial γ ℤ, μ ≠ 0 ∧ Bounded2 (uniformCertificateBound M g) μ ∧
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), HasCommonZeroAt Y c → aeval c μ = 0
def NonExceptionalDerivativeRelation : Prop := ∀ (F τ : Type) [Field F] [CharZero F] (t : τ → F) (a : F) (k : ℕ), ¬ Exceptional2 k t → AlgOfSize2 k t a →
  ∃ ρ : MvPolynomial (Option τ) ℤ, Bounded2 (2 ^ k * k) ρ ∧ aeval (fun o => o.elim a t) ρ = 0 ∧
    aeval (fun o : Option τ => o.elim a t) (pderiv none ρ) ≠ 0
def BoundedPolyCountBound : Prop := ∀ (σ : Type) [Fintype σ] (e : ℕ), {H : MvPolynomial σ ℤ | Bounded2 e H}.encard ≤ (T 8 (e + card σ) : ℕ)
def StructuralData {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) : Prop :=
  AlgebraicIndependent ℚ y ∧ card τ + card κ ≤ g ∧ ∀ l, AlgOfSize2 g y (w l)
def AlgebraicSizeClosure : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) (a : L),
  StructuralData g y w → QuotOfSize2 g w a → AlgOfSize2 (T 8 g) y a
def ValuationIntegralRelation : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L), StructuralData g y w →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ l, 1 ≤ O.valuation (w l)) →
    ∃ R : MvPolynomial κ ℤ, Bounded2 (T 20 g) R ∧ aeval w R = 0 ∧ R.coeff 0 ≠ 0

end
end SupplementaryConsequences.B
