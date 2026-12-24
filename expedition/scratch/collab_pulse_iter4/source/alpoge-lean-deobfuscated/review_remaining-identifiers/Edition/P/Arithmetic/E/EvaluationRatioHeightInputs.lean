/- Reading edition
Specifies local logarithmic derivative bounds and candidate set constructions, then
formulates their combination with weighted inequalities to obtain an evaluation ratio
height reduction.
-/

module
public import P.Consequences.C.CurveSpecializationAndHeightReductions
public import P.Arithmetic.W.WeightedHeightInequalityStatements
public import P.Arithmetic.L.LocalHeightAndProductFormulaStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves.heightBound29
open NumberField Module Polynomial IntermediateField ArithmeticCore.V StatementData ArithmeticResults.Curves2

def LocalLogDerivativeBounds : Prop := ∀ (k L F : Type) [Field k] [Field L] [Algebra k L] [Field F] [NumberField F] (M : Type)
  [Fintype M] (D : M → Derivation k L L) (z : RationalPoint2 L F) (S : Finset L) (Ξ : M → Finset L) (E : ℝ),
    (∀ i, (Ξ i).Nonempty) → (∀ i, ∀ u ∈ Ξ i, z.val (D i u / u) ≠ 0) →
    (∀ (w : FinitePlace F) i, (∀ c ∈ S, w (z.val c) = 1) → ∃ u ∈ Ξ i, w (z.val u) = 1) →
    Small2 D z S Ξ E → ∃ (μ : M → InfinitePlace F → ℝ) (ν : M → FinitePlace F → ℝ),
      (∀ i v, 0 < μ i v) ∧ (∀ i w, 0 < ν i w) ∧ (∀ i, (Function.mulSupport (ν i)).Finite) ∧
      (∀ i v, ∀ u ∈ Ξ i, v (z.val (D i u / u)) ≤ μ i v) ∧
      (∀ i w, ∀ u ∈ Ξ i, ((∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1) → w (z.val (D i u / u)) ≤ ν i w) ∧
      (∀ i v, ∃ u ∈ Ξ i, v (z.val (D i u / u)) = μ i v) ∧
      ∑ i, (∑ v, v.mult * Real.log (μ i v) + ∑ᶠ w, Real.log (ν i w)) / finrank ℚ F ≤ E

open Classical in
def EvaluationRatioCandidateSets : Prop := EvaluationRatioDerivativeProperties → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ 𝓑 : IntegralBasisData k K, 𝓑.Smooth2 → ∀ (M : Type) [Fintype M] [DecidableEq M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M))
    (j : 𝓑.Index2 ↪ M) (o : M) (a₀ a₁ : 𝓑.Index2), o ∉ Set.range j → a₀ ≠ a₁ → ∀ (localCandidates : M → Finset P.L)
    (candidates extraCandidates : Finset K), (∀ i, ∀ u ∈ localCandidates i, u ∈ P.sub2 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) →
    (∀ u ∈ candidates, 𝓑.D u ≠ 0) → (∀ u ∈ extraCandidates, 𝓑.D u ≠ 0) → ∃ Ξ targetFiltration : M → Finset P.L,
      Basic2 (P.pd ∘ Sum.inr) Ξ ∧ Basic2 (P.pd ∘ Sum.inr) targetFiltration ∧
      (∀ i, localCandidates i ∪ (candidates ∪ extraCandidates).map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ Ξ i ∩ targetFiltration i) ∧
      (∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ targetFiltration i) ∧
      ∀ i ∉ insert o (Set.range j), relativeEvalRatio P j o a₀ a₁ i ∈ Ξ i

def EvaluationRatioHeightFromInputs : Prop := EvaluationRatioCandidateSets → LocalLogDerivativeBounds → WeightedMixedDifferenceBound → WeightedPositiveDifferenceBound → WeightedZeroSumLowerBound → NonarchimedeanDeterminantBound →
  ArithmeticCore.ReciprocalDifferenceHeights.Frame.Local2.LogProductFormula2 → EvaluationRatioHeightReduction

end ArithmeticCore.HankelDeterminantsAndCurves.heightBound29
