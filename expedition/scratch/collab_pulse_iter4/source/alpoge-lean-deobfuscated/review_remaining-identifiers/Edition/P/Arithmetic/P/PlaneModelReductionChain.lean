/- Reading edition
Defines reduction statements linking regular differentials, integral bases, trace duals
and degree bounds, assembling them into the existence of plane models of bounded degree
for curves of genus at least two.
-/

module
public import P.Consequences.C.CurveDifferentialsAndTaylorDeterminants
public import P.Arithmetic.U.UniformityCountingStatements
public import P.Arithmetic.R.RegularDifferentialTraceStatements
public import P.Arithmetic.I.IntegralBasisStatements
public import P.Arithmetic.B.BaseChangeCurveStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Polynomial IntermediateField ArithmeticCore.V
open ArithmeticResults.Curves2 (IsCurveFunctionField DegreeLe2 regularDifferentials IntegralBasisData IsRegularDifferentialCoeff RegularDualBasisExistence DifferentialBasisProperties TwoChartIntegralBasisExistence TraceDualCriterion
  RegularBasisToPrimitiveModel Constructions3)

def TwoChartBasisReduction : Prop := RationalMatrixFactorization → EverywhereIntegralIsConstant → FiniteChartIntegralCharacterization → DifferentialsRankOne → FiniteChartIntegralBasis →
  IntegralClosureAtInfinity → RationalLatticeBasisTransfer → NormalizeTwoLatticeBasis → CurveFieldIsOneVar →
  ArithmeticResults.Curves2.TwoChartIntegralBasisExistence

def TraceDualBoundsReduction : Prop := RegularDifferentialTraceCriterion → ArithmeticResults.Curves2.TraceDualCriterion

def ModelDegreeBoundFromDifferentials : Prop := RegularDualBasisExistence → DifferentialBasisProperties → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  IsCurveFunctionField k K → ∀ t s : K, Transcendental k t → s ≠ 0 → IsRegularDifferentialCoeff k t s → IsRegularDifferentialCoeff k t (t * s) →
    Module.finrank k⟮t⟯ K + 1 ≤ 2 * ArithmeticResults.Curves2.genus2 k K

def RegularDifferentialsGenerate : Prop := RegularDualBasisExistence → DifferentialBasisProperties → ∀ (k K : Type) [Field k] [CharZero k] [Field K]
  [Algebra k K], IsCurveFunctionField k K → ∀ t s : K, Transcendental k t → s ≠ 0 → IsRegularDifferentialCoeff k t s → IsRegularDifferentialCoeff k t (t * s) →
    ∀ σ : Fin (ArithmeticResults.Curves2.genus2 k K) → K, LinearIndependent k σ → (∀ a, IsRegularDifferentialCoeff k t (σ a)) →
      adjoin k (insert t (Set.range σ)) = ⊤

def PrimitiveElementBound2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (g : ℕ)
  (σ : Fin g → K), Transcendental k t → FiniteDimensional k⟮t⟯ K → adjoin k (insert t (Set.range σ)) = ⊤ →
    ∃ e : ℕ, e ≤ g * Module.finrank k⟮t⟯ K ^ 2 ∧ k⟮t, ∑ a : Fin g, σ a * (e : K) ^ a.val⟯ = ⊤

def BivariateAnnihilatorDegreeBound : Prop := RegularDualBasisExistence → DifferentialBasisProperties → ∀ g m : ℕ, ∃ n : ℕ, ∀ (k K : Type) [Field k] [CharZero k]
  [Field K] [Algebra k K], IsCurveFunctionField k K → ArithmeticResults.Curves2.genus2 k K = g → ∀ t y : K, Transcendental k t →
    Module.finrank k⟮t⟯ K = m → IsRegularDifferentialCoeff k t y → k⟮t, y⟯ = ⊤ →
      ∃ G : k[X][X], ArithmeticResults.Curves2.importedIsModel G t y ∧ DegreeLe2 G n ∧ G.IsPrimitive

def PrimitiveModelReduction : Prop := ModelDegreeBoundFromDifferentials → RegularDifferentialsGenerate → PrimitiveElementBound2 → BivariateAnnihilatorDegreeBound →
  ArithmeticResults.Curves2.RegularBasisToPrimitiveModel

def RegularDifferentialCharacterization : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (w : Ω[K⁄k]),
  w ∈ regularDifferentials k K ↔ IsRegularDifferential k K w

def ExistsRegularPairWithT : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  2 ≤ ArithmeticResults.Curves2.genus2 k K → ∃ t s : K, Transcendental k t ∧ s ≠ 0 ∧ IsRegularDifferentialCoeff k t s ∧ IsRegularDifferentialCoeff k t (t * s)

def RegularPairReduction : Prop := RegularDifferentialRatioExists → DifferentialsRankOne → CurveFieldIsOneVar → RegularDifferentialCharacterization → ExistsRegularPairWithT

def PlaneModelReduction2 : Prop := ExistsRegularPairWithT → RegularDualBasisExistence → DifferentialBasisProperties → (∃ n, Constructions3 n) → PlaneModelExists

def BaseChangeAssembly : Prop := TensorProductIsDomain → BaseChangePreservesCurve → TensorFractionDerivationExtension → ArithmeticResults.Curves2.CurveBaseChangeWithDerivations


end ArithmeticCore.HankelDeterminantsAndCurves
