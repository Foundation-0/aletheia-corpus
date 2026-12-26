/- Reading edition
Defines local integrality conditions for differential coefficients and their alternating
derivatives, together with a finite valuation covering criterion for period
representation.
-/

module
public import P.Arithmetic.C.CurveBasesDifferentialsAndIndependentCopies
public import P.Arithmetic.R.RegularDifferentialTraceStatements
public import P.Arithmetic.U.UniformityCountingStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Polynomial IntermediateField ArithmeticCore.V
open ArithmeticResults.Curves2 (IsCurveFunctionField)

def LocalDifferentialUnitBounds : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ (D : Derivation k K K) (t : K), D t = 1 → ∀ (A : Type) [Fintype A] (s : A → K), (∀ a, IsRegularDifferential2 k t (s a)) →
    ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → ∃ u ∈ V, u⁻¹ ∈ V ∧ D u ≠ 0 ∧
      (∀ a, s a / D u ∈ V) ∧ ∀ a b, (s a * D (s b) - s b * D (s a)) / D u ^ 3 ∈ V

def ValuationCoverReduction : Prop := ∀ (k K U : Type) [Field k] [Field K] [Algebra k K] (Y : U → Finset K),
  (∀ u, ∀ y ∈ Y u, y ≠ 0) → (∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → ∃ u, ∀ y ∈ Y u, y ∈ V) →
    ∃ Ξ : Finset U, ∀ φ : Ξ → K, (∀ u : Ξ, φ u ∈ Y u.1) →
      ∃ P : MvPolynomial Ξ k, MvPolynomial.constantCoeff P = 0 ∧ MvPolynomial.aeval (fun u : Ξ => (φ u)⁻¹) P = 1

def DifferentialChartConstruction : Prop := LocalDifferentialUnitBounds → ValuationCoverReduction → PeriodRepresentation

def DerivationIntegrality2 : Prop := UniformizerExistence → UniformizerDifferentialGeneration → RegularDifferentialCriterion → CurveFieldIsOneVar → LocalDifferentialUnitBounds

end ArithmeticCore.HankelDeterminantsAndCurves
