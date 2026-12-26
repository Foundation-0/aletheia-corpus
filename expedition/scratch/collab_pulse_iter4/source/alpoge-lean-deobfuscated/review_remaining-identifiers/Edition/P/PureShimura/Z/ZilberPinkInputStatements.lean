/- Reading edition
States the propositional inputs of the argument, including a two-constant disk estimate,
existence of large-weight multipliers, integrality from homogeneous ideals, idempotent
subdomain decompositions, base configurations and projective embeddings by modular forms.
-/

import P.PureShimura.H.HodgeRepresentationLiftData

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds
open Matrix Complex
open W hiding forAllCoordinateEmbeddings hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open SubdataAndModularForms hiding BoundedThetaSetupExists ModularApproximation existsGradedFamily boundedHeightBasis uniformFromCore boundedSubdatumTransfer
open scoped Classical

def TwoConstantDiskEstimate : Prop := ∀ (n : ℕ) (f : ℂ → ℂ) (r η M : ℝ), DifferentiableOn ℂ f (Metric.ball 0 1) → 0 < r → r ≤ 1 →
  (∀ s ∈ Metric.ball (0 : ℂ) 1, ‖f s‖ ≤ M) → (∀ s ∈ Metric.ball (0 : ℂ) r, ‖f s‖ ≤ η) →
    ∀ q : ℂ, ‖q‖ ≤ 1 / 4 → ‖f q‖ ≤ 2 * η / r ^ n + M / 2 ^ n
def LargeWeightMultiplierExists : Prop := forAllGenerators fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, IsNonvanishingForm2 D (D.level2 3) k₀ u₀ ∧ (∀ y ∈ D.X, norm2 D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, GradingRep D Γ Y → HasCompatibleGaloisLift D B (t i) l → coefficientSpace D Γ l k f → (∃ C', ∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (norm2 D k f '' IsTrivialOn D (realSquareMatrix l)) C → ∃ y ∈ IsTrivialOn D (realSquareMatrix l),
      C ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ c) * norm2 D (k₀ + k) (u₀ * f) y)
def IntegralityFromHomogeneousIdeal : Prop := ∀ (e : ℕ) (L : Type) [Field L] (j : MvPolynomial (Fin (e + 1)) ℂ →+* L) (ψ : L) (δ a K : ℕ)
  (I : Submodule ℂ (MvPolynomial (Fin (e + 1)) ℂ)), Function.Injective j → (∃ b : Fin (δ + 1) → MvPolynomial (Fin (e + 1)) ℂ,
    b ≠ 0 ∧ ∑ i, j (b i) * ψ⁻¹ ^ (i : ℕ) = 0) → I ≤ MvPolynomial.homogeneousSubmodule _ ℂ K →
  (K - a + e).choose e < Module.finrank ℂ I → (∀ P ∈ I, j.IsIntegralElem (j P * ψ ^ (δ * a))) → j.IsIntegralElem ψ
def SubdomainIdempotentDecomposition : Prop := ∀ D₀ D ι N X, isIrreducibleDatum D₀ → isIrreducibleDatum D → AdmissibleExtension D₀ D ι N X → (∀ gen3 ∈ boundedIntegralGeneratorData D₀, ∃ ω ∈ boundedIntegralGeneratorData D, ι * gen3 = ω * ι) ∧
  ∃ (d : ℕ) (ε : Fin d → SquareMatrix D.n ℝ) (P : Fin d → SquareMatrix D₀.n ℝ) (π : Fin d → Matrix (Fin D₀.n) (Fin D.n) ℝ), ∑ v, ε v = 1 ∧
    Submodule.span ℝ (Set.range ε) = Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D) ∧
    Submodule.span ℝ (Set.range P) = Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D₀) ∧ ∀ v, P v ≠ 0 ∧ ε v * ε v = ε v ∧ P v * P v = P v ∧
      (∀ w, (v ≠ w → ε v * ε w = 0) ∧ (P v ≠ P w → P v * P w = 0)) ∧ π v * realMatrix ι = P v ∧ ε v * realMatrix ι * π v = ε v ∧ π v * ε v = π v ∧
      (Finset.univ.filter fun w => P w * P v ≠ 0).card * D₀.n = D.n ∧ (ε v * realMatrix ι)ᵀ * killingMatrix2 D.L ℝ * realMatrix ι = (P v)ᵀ * killingMatrix2 D₀.L ℝ
def ExponentVectorLiftExists : Prop := ∀ D₀ D ι N X (t₀ : Fin 2 → SquareMatrix D₀.n ℚ), isIrreducibleDatum D₀ → isIrreducibleDatum D → AdmissibleExtension D₀ D ι N X →
  (∀ i, ∀ ω ∈ boundedIntegralGeneratorData D₀, ω * t₀ i = t₀ i * ω) → ∃ t, ExponentVector D ι t₀ t
def BoundedCenterConfiguration : Prop := forAllGenerators fun c D X y t => HasNonscalarAdjointCommutant D ∧ IsReduced2 D ((X + 2) ^ c) y ∧ (∀ v ∈ D.pp y, (∀ i, reindexRat (t i) v = -v) → v = 0) ∧
  ∀ i, D.EquivariantBasisChanges D (t i) ∧ t i * t i = 1 ∧ reindexRat (t i) y = y ∧ (∃ P ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (Vec2 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, reindexRat (t i) v = v →
      ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) ∧ ∀ B l, HasCompatibleGaloisLift D B (t i) l → D.EquivariantBasisChanges D l ∧ l * l = 1 ∧ hasBoundedDenominator ((X + B + 2) ^ c) l
def DomainModelTransitionAndLift : Prop := forAllPeriodPoints fun c D X => ∀ B α y T, D.EquivariantBasisChanges D α → hasBoundedDenominator B α → hasFamilySizeWithAdvice D (realSquareMatrix α) ∧ D.EquivariantBasisChanges D α⁻¹ ∧ hasBoundedDenominator ((X + B + 2) ^ c) α⁻¹ ∧
  (IsReduced2 D T y → IsReduced2 D ((X + B + T + 2) ^ c) (reindexRat α y)) ∧ (SubFamily D T y → SubFamily D ((X + B + T + 2) ^ c) (reindexRat α y)) ∧
    (B = 1 → hasBoundedDenominator 1 α⁻¹ → (IsReduced2 D T y → IsReduced2 D T (reindexRat α y)) ∧ (SubFamily D T y → SubFamily D T (reindexRat α y)))
def ProjectiveEmbeddingFromForms : Prop := ∀ (D : Datum2) Γ Y w (κ : Type) [Fintype κ] (z : Vec2 D.n ℝ → κ → ℂ), isIrreducibleDatum D → GradingRep D Γ Y → 0 < w →
  (∀ i, coefficientSpace D Γ 1 w (z · i)) → (∀ k f, D.IsAutomorphicForm 3 (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) →
    (∃ I : Fin (domainComplexDimension D + 1) → κ, IsNondegenerate2 D.X fun y => z y ∘ I) ∧ ∀ Γ' Y' k f, GradingRep D Γ' Y' → coefficientSpace D Γ' 1 (w * k) f → Int D.X Set.univ k f z
def LinearProjectiveEmbedding : Prop := ∀ (D : Datum2) M w r (z : Vec2 D.n ℝ → Fin r → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.IsAutomorphicForm M w (z · i)) →
  (∀ k f, D.IsAutomorphicForm M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) → ∃ A : Matrix (Fin (domainComplexDimension D + 1)) (Fin r) ℂ,
    IsNondegenerate2 D.X (fun x => A *ᵥ z x) ∧ ∀ Γ Y k f, GradingRep D Γ Y → coefficientSpace D Γ 1 (w * k) f → Int D.X Set.univ k f fun x => A *ᵥ z x

end PureShimura2.ModularFunctionBounds
