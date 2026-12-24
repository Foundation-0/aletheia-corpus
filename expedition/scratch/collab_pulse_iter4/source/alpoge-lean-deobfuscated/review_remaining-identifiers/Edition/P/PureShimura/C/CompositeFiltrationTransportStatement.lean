/- Reading edition
Defines a large proposition asserting that composed filtration and chart data transport
matrix relations along group elements, and shows it implies a related statement used as a
coercion.
-/

import P.PureShimura.U.UniformConjugatorBoundStatement
import P.SpecialPoints.B.BoundedWitnessBlocksForData
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.CommutantLifting
open Matrix
open W hiding forAllCoordinateEmbeddings hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open SubdataAndModularForms hiding BoundedThetaSetupExists ModularApproximation existsGradedFamily boundedHeightBasis uniformFromCore boundedSubdatumTransfer
open ModularFunctionBounds
def CompositeTransportStatement : Prop := ∀ D₀ m₀ ρ₀ backMap a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁, GaussianFiltrationData (D := D₀) (m := m₀) ρ₀ backMap a₀ y₀ z₀ t₀ e₀ →
  FixedLocusEmbedding D₀ (t₀ i) H₀ φ₀ c₀ → CutOutInWeight2 H₀ y' s₀ → FixedLocusEmbedding H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ Intertwining2 ρ₀ a₀ φ₀, b * hMem8 e₁ = hMem8 e₁ * b) →
  DualityCondition ρ₀ backMap a₀ (reindexRat φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∀ n, PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.residualTerm2 ρ₀ backMap a₀ y₀ z₀ t₀ e₀).conj2 ((PureShimuraBounds2.WeightedTensor.transport2 H₀ y' s₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition φ₀).conj2 ((PureShimuraBounds2.WeightedTensor.Condition H₁).conj2 ((PureShimuraBounds2.WeightedTensor.Condition φ₁).conj2 ((PureShimuraBounds2.WeightedTensor.extendedMatrixBound ρ₀ backMap a₀ (φ₀*φ₁) e₁).conj2 (PureShimuraBounds2.WeightedTensor.Condition n))))))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 72) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l', D.n ≤ n →
    AdmissibleExtension D₀ D ι X X → ExponentVector D ι t₀ t → HasLocalFactorNetwork (m := m) ρ ψ a z (reindexRat ι y₀) t e X q → shareChannel ρ ψ a z ι ρ₀ backMap a₀ z₀ e₀ e X → neatCompatibleMonoid D X α →
    l * α = α * t i → HasIntertwiningLift ρ ψ a (realSquareMatrix α) (e i) e' → hasBoundedDenominator X e' → FixedLocusEmbedding D l H φ (reindexRat (α * ι) c₀) → hasBoundedDenominator 1 φ → φ * ι' = α * ι * φ₀ →
    AdmissibleExtension H₀ H ι' X X → ExponentVector H ι' s₀ s → HasCompatibleGaloisLift H X (s j) l' → ∃ d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) (g : SquareMatrix m ℤ) A, 0 < N →
      A = (fun x => reindexRat φ x + reindexRat (α * ι) c₀) '' IsTrivialOn H (realSquareMatrix l') → ∀ x ∈ A, ∀ x' ∈ A, sameValueAt (d * N) g 1 → (Transfer4.queryKey g)ᵀ * ψ * Transfer4.queryKey g = ψ →
      Transfer4.queryKey g * (1 - e') = 1 - e' → realSquareMatrix (Transfer4.queryKey g) * (doubledPeriodMatrix ρ z x * realSquareMatrix e') = doubledPeriodMatrix ρ z x' * realSquareMatrix e' * realSquareMatrix (Transfer4.queryKey g) →
      ∃ γ ∈ D.level2 N, queryKey γ * l = l * queryKey γ ∧ act2 γ '' A = A ∧ act2 γ x = x' ∧
        ∀ y, reindexRat l y = y → realSquareMatrix (Transfer4.queryKey g) * (doubledPeriodMatrix ρ z y * realSquareMatrix e') = doubledPeriodMatrix ρ z (act2 γ y) * realSquareMatrix e' * realSquareMatrix (Transfer4.queryKey g)
theorem CompositeTransportStatement.to_combined_input : CompositeTransportStatement  → UniformConjugatorBound  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance CompositeTransportStatement.coe : Coe (CompositeTransportStatement ) (UniformConjugatorBound ) := ⟨CompositeTransportStatement.to_combined_input⟩
end PureShimura2.CommutantLifting
