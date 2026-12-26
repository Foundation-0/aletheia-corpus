/- Reading edition
Specifies the analytic, algebraic, and geometric interface statements for the model
valuation pipeline, including dense loci, derivation extensions, Jacobian bounds, and
staged assembly implications.
-/

import P.PureShimura.V.ValuationDerivationTranscendence
import P.PureShimura.M.ModularFunctionBoundStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights
open Matrix MvPolynomial
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation heightBound24 isGaussValued logDerivIntegral logDerivIntegralityExtends boundedIntegralFromGaloisBound
open EntrywiseAnalyticAt (blockMinGram)

def PrimeZeroLocusOpenDense : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)), P.IsPrime → ∀ h ∉ P,
  zeroLocus ℂ P ⊆ closure {x ∈ zeroLocus ℂ P | eval x h ≠ 0}
def PeriodRepresentationOfChartBounds : Prop := ∀ (E B : Type) [TopologicalSpace E] [T2Space E] [TopologicalSpace B] [T2Space B] [LocallyConnectedSpace B]
  (p : E → B) (U : Set B) (G : Set (E → E)), Continuous p → IsOpen U → IsLocalHomeomorphOn p (p ⁻¹' U) →
  (∀ g ∈ G, Continuous g ∧ ∀ x, p (g x) = p x) →
  (∀ b ∈ U, ∃ K, IsCompact K ∧ ∀ᶠ b' in nhds b, ∀ x, p x = b' → ∃ g ∈ G, ∃ k ∈ K, x = g k) → IsCoveringMapOn p U
def derivationExtends : Prop := ∀ (R : Type) [CommRing R] (ι : R →+* ℂ) (d : R →+ ℂ), Function.Injective ι →
  (∀ a b, d (a * b) = ι a * d b + ι b * d a) → ∃ δ : Derivation ℚ ℂ ℂ, ∀ a, δ (ι a) = d a
def DenseTransverseLinearMaps : Prop := ∀ (e r : ℕ) (Ω : Set (Fin e → ℂ)) (z : (Fin e → ℂ) → Fin r → ℂ), IsOpen Ω → DifferentiableOn ℂ z Ω →
  Dense {c : Fin e → Fin r → ℂ | ∀ v ∈ Ω, z v ≠ 0 → of c *ᵥ z v = 0 → ∀ ξ, of c *ᵥ fderiv ℂ z v ξ = 0 → ξ = 0}

section
variable (D : Datum2) (β : Fin (domainComplexDimension D) → Vec2 D.n ℂ)
def SampleDomain : Set (Fin (domainComplexDimension D) → ℂ) := {v | ∑ i, v i • β i ∈ D.co D.y₀ '' D.X}
def point2 (v : Fin (domainComplexDimension D) → ℂ) : Vec2 D.n ℝ := Function.invFunOn (D.co D.y₀) D.X (∑ i, v i • β i)
def IsGoodSection (M w : ℕ) (s : Vec2 D.n ℝ → Fin (domainComplexDimension D + 1) → ℂ) (𝔇 : MvPolynomial (Fin (domainComplexDimension D + 1)) ℂ) (h : Vec2 D.n ℝ → ℂ) : Prop := ExpansionTermIndex D β ∧
  (∃ m, D.IsAutomorphicForm M m h ∧ m + (w * (domainComplexDimension D + 1) + 1) = w * 𝔇.totalDegree) ∧ ∀ y ∈ D.X, eval (s y) 𝔇 = h y * directionalJetDet D β s y
end
def ModelChartReductionBridge : Prop := ∀ D : Datum2, (∃ β, ExpansionTermIndex D β) ∧ Set.InjOn (D.co D.y₀) D.X ∧ ∀ β, ExpansionTermIndex D β → IsOpen (SampleDomain D β) ∧ Convex ℝ (SampleDomain D β) ∧
  Bornology.IsBounded (SampleDomain D β) ∧ ContinuousOn (point2 D β) (SampleDomain D β) ∧
    ∃ cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ, ContinuousOn cd D.X ∧ ∀ y ∈ D.X, ∑ i, cd y i • β i = D.co D.y₀ y
def ChartBallJacobianDetBound : Prop := ∀ (D : Datum2) β, ExpansionTermIndex D β → ∃ C : ℝ, ∀ φ : (Fin (domainComplexDimension D) → ℂ) → Fin (domainComplexDimension D) → ℂ,
  DifferentiableOn ℂ φ (Metric.ball 0 1) → Set.MapsTo φ (Metric.ball 0 1) (SampleDomain D β) →
    ‖(fderiv ℂ φ 0).det‖ ^ 2 ≤ C * blockMinGram D (point2 D β (φ 0))
def existsUnitJacobianMinor : Prop := ∀ (D D' : Datum2) α (N : ℕ) β β', D'.EquivariantBasisChanges D α → (∀ i k, (α i k).den ∣ N) → 0 < N → ExpansionTermIndex D β → ExpansionTermIndex D' β' →
  Set.SurjOn (reindexRat α) D'.X D.X ∧ ∃ (h : domainComplexDimension D' = domainComplexDimension D) (J : Vec2 D'.n ℝ → Matrix (Fin (domainComplexDimension D')) (Fin (domainComplexDimension D')) ℂ),
    (∀ y ∈ D'.X, (J y).det ≠ 0) ∧ D'.IsHolomorphicAtIdentity (fun y => (J y).det) ∧ (∀ f, D.IsHolomorphicAtIdentity f → D'.IsHolomorphicAtIdentity (fun x => f (reindexRat α x)) ∧ ∀ y ∈ D'.X, ∀ i,
      directionalDeriv D' (β' i) (fun x => f (reindexRat α x)) y = ∑ k, J y i k * directionalDeriv D (β (k.cast h)) f (reindexRat α y)) ∧ ∀ M k f, D.IsAutomorphicForm M k f →
        D'.IsAutomorphicForm (M * N ^ 2 * (killingMatrix2 D'.L ℤ).det.natAbs) k fun y => (J y).det ^ k * f (reindexRat α y)
def heightBound24 : Prop := forAllCoordinateEmbeddings fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → logBalancedWordCount D M w z β lam ((Δ + 2) ^ c) B →
  ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, GaussianRayAgreement D z Ξ ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ (∃ h, IsGoodSection D β M w s 𝔇 h) ∧
    ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) d ∧ IntegralBoundedRelation D.X ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c)
      (w * (domainComplexDimension D + 1) + 1) (fun y => d * (lam * directionalJetDet D β s y ^ w)) s
def ModelProjectiveEmbeddingBounds (S : Scheme2) : Prop := ∀ D₀, SubdataAndModularForms.hasBoundedRepresentationData D₀ → ∀ n, ∃ (c : ℕ) (r : Datum2 → ℕ → ℕ)
  (z : ∀ D M, Vec2 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, CoordinateRankEmbedding D M w (z D M) ((X + 2) ^ c) ∧ scaledOrbitSet D M w ((S.C D).θ M) (z D M) ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X →
    ∃ s 𝔇 β h, GaussianRayAgreement D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ IsGoodSection D β M w s 𝔇 h) ∧
  ∀ D' ι' M', isIrreducibleDatum D' → AdmissibleExtension D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic ((X + Real.log N + 2) ^ c) d ∧ ∀ α, AdmissibleExtension D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.IsHolomorphicAtIdentity j ∧ ExplicitAbc D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (reindexRat α y)) (z D' M')
theorem model_embedding_bounds_to_lift (S : Scheme2) (h : ModelProjectiveEmbeddingBounds S) : SubdataAndModularForms.ModelProjectiveEmbeddingBounds S := fun D₀ h₀ n => by
  obtain ⟨c, r, z, hz⟩ := h D₀ h₀ n
  refine ⟨c, r, z, fun D ι X M a b c d e f => ?_⟩
  obtain ⟨⟨w, h1, h2, h3⟩, h4⟩ := hz D ι X M a b c d e f
  exact ⟨⟨w, h1, h2⟩, fun Ξ hXi => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ hXi; ⟨s, 𝔇, h5⟩, h4⟩
def LocalExpansionAssembly : Prop := ModelChartReductionBridge → LinearRelationBound
def LambdaPowerConstancyStage : Prop := ModelChartReductionBridge → SubdataAndModularForms.QuotientGrowthBound → LinearRelationBound → existsGoodWronskianScalar
def UniformDimensionBoundStage : Prop := ModelChartReductionBridge → LinearRelationBound → uniformDimensionWitnessBound
def UniformizationReduction : Prop := ModelChartReductionBridge → existsUnitJacobianMinor → GaloisTransportOfLieDomains → GaloisTransportOfHomomorphisms → LevelThreeSpecialSetSpec → ∀ S, RationalImageAndCanonicalHeightBound S
def FiniteSetRayWitnessStage : Prop := ThetaBaseExistence → ModelChartReductionBridge → SubdataAndModularForms.QuotientGrowthBound → PrimeZeroLocusOpenDense → PeriodRepresentationOfChartBounds → DenseTransverseLinearMaps → heightBound24
def DomainComparisonMultiplierStage : Prop := ThetaBaseExistence → ModelChartReductionBridge → SubdataAndModularForms.QuotientGrowthBound → PrimeZeroLocusOpenDense → derivationExtends → ChartBallJacobianDetBound → existsUnitJacobianMinor → analyticFiber → zeroTubeVolumeBound → remezPolynomialBound → logDerivValencyBound → heightBound24 → crossIntegralityBound
def uniformFromCore : Prop := ∀ S, ModelChartReductionBridge → SubdataAndModularForms.boundedSectionSpan → SubdataAndModularForms.boundedPointVanishingCriterion → ModularFunctionBounds.boundedHeightBasis → SubdataAndModularForms.thetaFrameFromSpanningSections S → RationalImageAndCanonicalHeightBound S → existsGoodWronskianScalar → heightBound24 → crossIntegralityBound → uniformDimensionWitnessBound → SubdataAndModularForms.embeddingFactorizationBound → ModularFunctionBounds.nonvanishingAtTranslate → ModularFunctionBounds.ExistsBoundedModularForm → ModelProjectiveEmbeddingBounds S

end PureShimura2.ModelValuationsAndHeights
