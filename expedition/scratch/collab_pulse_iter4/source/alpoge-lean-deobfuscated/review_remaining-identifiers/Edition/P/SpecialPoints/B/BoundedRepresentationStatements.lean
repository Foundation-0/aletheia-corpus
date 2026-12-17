/- Reading edition
Defines the boundedness statements of the main reduction, covering bounded Lie
representations, polynomial retractions, conjugator pairs, term models and descended
sections, and asserts that together they imply the final iterated bound.
-/

import P.SpecialPoints.E.EffectiveLieDataAndRepresentationBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound
open PureShimura2 Matrix Finset
open PureShimura2.LieFrameReduction hiding Condition CoordStepRel DensePeriodSubspaceIsTop TriBits
open PureShimura2.Top (TriBits)
open PureShimura2.W (reindexRat)
open PureShimura2.SubdataAndModularForms (hMem8 Intertwining2)
section
variable (R : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (E : TriBits) (h : ι → ℂ) (ν : IsIntegralAutomorph → ι → ℤ) (𝔪 subspace3 residueSpace2 : Submodule ℂ (weights5 ι))
def BoundedRepresentation : Prop := ∃ (k : ℕ) (B : IntSquareMatrix k) (e : Fin k → weights5 ι) (c : Fin k → ℂ) (μ : IsIntegralAutomorph → Fin k → ℤ), (∀ i, Condition R (e i)) ∧ 2 ≤ k ∧ Bᵀ = B ∧
  B.PosDef ∧ (∀ S : Set (Fin k), S.Nonempty → (∀ i ∈ S, ∀ j, B i j ≠ 0 → j ∈ S) → S = Set.univ) ∧ (∃ σ, μ σ ≠ 0) ∧
  (∀ i, B i i = 2 ∧ e i ≠ 0 ∧ IsIntegralMatrix2 E (e i) ∧ (e i)ᴴ * diagonal h + c i • (diagonal h * (e i)ᵀ) = 0 ∧
    (∀ σ, e i * degree4 (ν σ) - degree4 (ν σ) * e i = μ σ i • e i) ∧ ∀ j, (i ≠ j → B i j ≤ 0 ∧ e i * (e j)ᵀ = (e j)ᵀ * e i) ∧
      (e j * (e j)ᵀ - (e j)ᵀ * e j) * e i - e i * (e j * (e j)ᵀ - (e j)ᵀ * e j) = B i j • e i) ∧
  IsLeast {W : Submodule ℂ (weights5 ι) | (∀ X ∈ W, HasLocalProductExpansion X W) ∧ ∀ i, e i ∈ W ∧ (e i)ᵀ ∈ W} subspace3
def BoundedPolynomialRetraction (U U' : Finset ι) : Prop := UniformResiduesBelowDepth h ν subspace3 residueSpace2 U U' ∧ ∃ Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ), (∀ p q, SizeAtMost2 R (Ψ p q)) ∧
  let G := fun g : weights5 ι => Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)
  G 1 = 1 ∧ ∀ g : weights5 ι, g * (1 - blockProjectionMatrix U') = 1 - blockProjectionMatrix U' → (∀ C, fiberTranslationCentralizer residueSpace2 C → blockProjectionMatrix U' * C * blockProjectionMatrix U' * g = g * (blockProjectionMatrix U' * C * blockProjectionMatrix U')) →
    g.det = 1 → (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → G g * blockProjectionMatrix U' = g * blockProjectionMatrix U' ∧
      (∀ C, fiberTranslationCentralizer residueSpace2 C → C * G g = G g * C) ∧ (∀ W : Submodule ℂ (weights5 ι), (∀ X ∈ residueSpace2, HasLocalProductExpansion X W) → ∃ G', G' * G g = 1 ∧
        ∀ X ∈ W, G g * X * G' ∈ W) ∧ ∀ g', g'ᵀ * diagonal h * g = diagonal h → (G g')ᵀ * diagonal h * G g = diagonal h
def upperThreshold (D : Datum2) (J : Vec2 D.n ℝ) (ρ : Vec2 D.n ℂ →ₗ[ℂ] weights5 ι) : Prop :=
  isBoundedDatum D R ∧ IsIrreducibleClosed R J ∧ IsBoundedIntegral R E ∧ Fintype.card ι ≤ R ∧ ∀ k, Condition R (ρ (Pi.single k 1))
end
variable (F : Sc)
def BoundedPointsAndRepresentations : Prop := ForAllEmbeddedDomainCoordinates fun {r} A 𝓜 _ s E h ν 𝔪 => ∀ R, ScaleAtLeast65536 R → r ≤ R → #s ≤ F R ∧ (∀ p ∈ s, ∀ i, |p i| ≤ F R) ∧
  ∀ I I' β, OddBlockData A 𝓜 I I' β → ∀ i, BoundedRepresentation R E h ν (𝔪 (I' i))
def BoundedConjugatorPair : Prop := ForAllEmbeddedDomainCoordinates fun A 𝓜 ϖ s E h ν 𝔪 => ∀ R I I' β π, ScaleAtLeast65536 R → #s ≤ R → IsIrreducibleClosed R h → OddBlockData A 𝓜 I I' β → ∃ K K', Condition (F R) K ∧ Condition (F R) K' ∧
  (∀ I₁, I ⊆ I₁ → IsAdmissibleConjugator E h ν (𝔪 I₁) K K') ∧ (∀ C, fiberTranslationCentralizer (𝔪 I) C → C * K = K * C) ∧ TrivialAnticommutant ν (𝔪 I) (fun i => Upper s (I' i) (π i)) K K' ∧
  ∀ col, RealizationData A 𝓜 ϖ s col I' β π → LieFrameReduction.CoordStepRel (fun i => Upper s (I' i) (π i)) K'
def RetractionForLocalCharts : Prop := ForAllEmbeddedDomainCoordinates fun A 𝓜 ϖ s _ h ν 𝔪 => ∀ R I' π n (g : Fin n → _), ScaleAtLeast65536 R → #s ≤ R → n ≤ R → LocalAlgebraicChart A 𝓜 ϖ s I' π g → IsConnected3 A (univ.image g) →
  ∃ U', BoundedPolynomialRetraction (F R) h ν (𝔪 I') (𝔪 (univ.image g)) (Upper s I' π) U'
def BoundedTermModelExists : Prop := ∀ (D : Datum2) R J E r A (P : Lie.RationalSlTwoFrame D.L J E (r := r) A ⊤) ϖ (s : Finset (IntVector r)) col (n : IsIntegralAutomorph → ℤ), isBoundedDatum D R → SubFamily R P → #s ≤ R →
  (∀ p ∈ s, ∀ i, |p i| ≤ (R : ℕ)) → (∀ σ, |n σ| ≤ R) → J ∈ D.X → Lie.IsSpecialPoint E → P.IsGaloisCompatible2 → WeightStringData A ϖ s col →
  (∀ σ τ : IsIntegralAutomorph, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) → n τ = -n σ - 1)) →
  ∃ η : Fin r → ℝ, (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ P.μ (.refl ℂ) i) ∧ ∃ ρ, ∃ m ≤ F R, ∃ β ϱ ψ a z,
    termModel (m := m) J E (fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (mul_supported A ϖ s col univ) ρ β ϱ ψ a z n ∧ upperThreshold (F R) E D J ρ ∧
      (IsIrreducibleClosed (F R) fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧ Condition (F R) β ∧ ReducedFourVertexData (F R) ψ ∧ ReducedFourVertexData (F R) a ∧ Condition (F R) z
def BoundedDescendedSections : Prop := (ForallBoundedRoot fun D J E _ _ _ _ _ _ ρ => ∀ R U t, upperThreshold R E D J ρ → firstCoordsSubmodule ρ (totalVariationDistance U) t → ReducedFourVertexData (F R) t) ∧
  ForallTermModel fun _ _ _ ι _ _ _ _ _ _ m β _ _ _ _ _ => ∀ R X c, ScaleAtLeast65536 R → Fintype.card ι ≤ R → m ≤ R → Condition R β → Condition R X → Intertwines β X c → ReducedFourVertexData (F R) c
def BoundedSubdatumReduction : Prop := ForallBoundedRoot fun D J E _ _ _ h ν 𝔪 ρ => ∀ R subspace3 U t, upperThreshold R E D J ρ → LieFrameReduction.logT E h ν 𝔪 subspace3 U → BoundedRepresentation R E h ν subspace3 → firstCoordsSubmodule ρ (totalVariationDistance U) t → D.EquivariantBasisChanges D t →
  reindexRat t J = J → SubdataAndModularForms.HasNonscalarAdjointCommutant D → ∃ H φ c J', boundedSubdatumEmbedding (F R) D t H φ c ∧ reindexRat φ J' + c = J ∧ SubdataAndModularForms.HasNonscalarAdjointCommutant H ∧ hasBoundedFullSymmetricFrame (F R) H ∧
    IsRootOfBoundedPoly H J' E h ν subspace3 (ρ ∘ₗ (hMem8 φ).mulVecLin) ∧ upperThreshold (F R) E H J' (ρ ∘ₗ (hMem8 φ).mulVecLin)
def BoundedIntertwiningMatrixLift : Prop := ForallTermModel fun D J E ι _ _ h ν _ ρ m β ϱ ψ a _ _ => ∀ R (H H' : Datum2) (φ : Matrix (Fin D.n) (Fin H.n) ℚ)
  (φ' : Matrix (Fin D.n) (Fin H'.n) ℚ) J' weights2 subspace3 residueSpace2 U U' e, ScaleAtLeast65536 R → Fintype.card ι ≤ R → m ≤ R → Condition R β →
  IsRootOfBoundedPoly H J' E h ν subspace3 (ρ ∘ₗ (hMem8 φ).mulVecLin) → IsRootOfBoundedPoly H' weights2 E h ν residueSpace2 (ρ ∘ₗ (hMem8 φ').mulVecLin) → BoundedPolynomialRetraction R h ν subspace3 residueSpace2 U U' → Intertwines β (blockProjectionMatrix U) e →
  ∃ e', e' * e = e' ∧ (∀ b ∈ Intertwining2 ϱ a φ, b * hMem8 e' = hMem8 e' * b) ∧ boundedPolynomialMatrixLift (F R) ϱ ψ a J φ' e'
def AssemblyOfIngredients : Prop := ∀ F, MonotoneWithAckermannLowerBound F → frameCoordinateAndSubspaceBounds F → boundedWeightRealization F → BoundedPointsAndRepresentations F → BoundedConjugatorPair F → RetractionForLocalCharts F → BoundedTermModelExists F → BoundedDescendedSections F → BoundedSubdatumReduction F → BoundedIntertwiningMatrixLift F → positiveRepresentationTraceBounds (hxPolar F)
end PureShimuraBounds2.LatticeExpressionJoinBound
