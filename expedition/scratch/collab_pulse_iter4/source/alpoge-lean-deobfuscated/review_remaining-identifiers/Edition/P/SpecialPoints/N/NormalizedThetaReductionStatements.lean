/- Reading edition
Refines the reduction hypotheses with bounded period representations, normalized theta
systems, finite-set pullback multipliers and invariance conditions for projective images.
-/

import P.SpecialPoints.T.TorsionValueReductionStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds
open PureShimura2 PureShimura2.Datum2 Matrix MvPolynomial Filter Topology
open Siegel2 (NonzeroScalarProportional)
open W (isIrreducibleDatum AdmissibleExtension domainComplexDimension reindexRat realSquareMatrix)
open SubdataAndModularForms (coefficientSpace GradingRep Span)
open scaleFactor5 (HasBoundedDuplicationModel LocalAlgebraicChart ExpansionTermIndex padicGL IsCompactFactorProjection ParameterFiberPair translateFamily isChartAnalyticAt)
variable (F : ℕ → ℕ)

def RestrictsWithDiagonal (D : Datum2) (b : ℕ) : Prop := ∃ g ≤ b, ∃ m ≤ b, ∃ c : HermitianTransfer.PeriodRepresentation D.L D.y₀ g m,
  (∀ i, ReducedFourVertexData b (c.ρ i)) ∧ (∀ i, ReducedFourVertexData b (c.z i)) ∧ ∀ i, flagWeightsSatisfy b (c.t i)
def BoundedPeriodDichotomy : Prop := ∀ D R, isBoundedDatum D R → isIrreducibleDatum D → RestrictsWithDiagonal D (F R) ∨
  ∃ D' ι, isBoundedDatum D' (F R) ∧ isIrreducibleDatum D' ∧ ReducedFourVertexData (F R) ι ∧ AdmissibleExtension D D' ι (F R) (F R) ∧ FixedPointSamplingData F D' (F R)
def ColumnsFromBoundedPeriods : Prop := ∀ D R, isBoundedDatum D R → isIrreducibleDatum D → RestrictsWithDiagonal D R → HasCoordinateColumns F D R

def DomainProjectionEntryBounds : Prop := ∀ D R e, isBoundedDatum D R → IsCompactFactorProjection D e → ∀ i j, flagWeightsSatisfy (F R) (e i j)
def LocalConstancyOfEigenfunction : Prop := ∀ (D : Datum2) α u a, ∀ c ∈ D.X, FormAlgebra D c α → isChartAnalyticAt D u c → u c ≠ 0 → (∀ᶠ x in 𝓝[D.X] c, u (reindexRat α x) = a * u x) →
  ∀ᶠ x in 𝓝[D.X] c, u x = u c
def RetractionForLocalCharts : Prop := ∀ (D : Datum2) (K : LocalAlgebraicChart D) M k r (θ : _ → Fin r → ℂ), 0 < M → 3 ∣ M → ExpansionTermIndex M k θ → ∀ x ∈ D.X,
  Function.Injective (fderiv ℂ (fun p i => K.hat k (θ · i) p) (1, K.cd x)) ∧ (∃ O ∈ 𝓝[D.X] x, ∀ a ∈ O, ∀ b ∈ O, NonzeroScalarProportional (θ a) (θ b) → a = b) ∧
  ∀ x' ∈ D.X, ∀ θ' : _ → Fin r → ℂ, (∀ i, isChartAnalyticAt D (θ' · i) x') → NonzeroScalarProportional (θ x) (θ' x') →
    (∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous j → (∀ y ∈ D.X, eval (θ y) P = 0) → ∀ᶠ y in 𝓝[D.X] x', eval (θ' y) P = 0) →
    ∃ (ψ : _ → Vec2 D.n ℝ) (J : _ → ℂ), ψ x' = x ∧ isChartAnalyticAt D J x' ∧ (∀ i, isChartAnalyticAt D (fun y => K.cd (ψ y) i) x') ∧ ∀ᶠ y in 𝓝[D.X] x', ψ y ∈ D.X ∧ θ' y = J y ^ k • θ (ψ y)
def FiniteFamilyFormExpansion : Prop := ForallBoundedForm F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) j (κ : Type) [Fintype κ] (f : _ → κ → ℂ), logT M B →
  w + r + j + Fintype.card κ ≤ B → IndependentExpansion D M w η → Val F D B η → (∀ i, D.IsAutomorphicForm M (w * j) (f · i)) → Db D (w * j) f → Val F D B f →
    HasScaledHomogeneousExpansion D (flagWeightsSatisfy (F^[9] B)) j η f
def BoundedThetaActionMatrices : Prop := ForallBoundedForm F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ), logT M B → w + r ≤ B → IndependentExpansion D M w η → Val F D B η → ∀ γ ∈ D.level2 3,
  ∃ A : Matrix (Fin r) (Fin r) ℂ, (∀ i j, flagWeightsSatisfy (F^[9] B) (A i j)) ∧ ∀ y ∈ D.X, ∀ i, EntrywiseAnalyticAt.certificateBoxes D γ w (η · i) y = (A *ᵥ η y) i
def NormalizedExpansion (D : Datum2) (M w : ℕ) {r : ℕ} (η : Vec2 D.n ℝ → Fin r → ℂ) : Prop := ExpansionTermIndex M w η ∧ ‖η D.y₀‖ = 1
def NormalizedThetaFromFaithful : Prop := ForallBoundedForm F fun D R => Has2 F D (IndependentExpansion D) R → Has2 (hxPolar (hxPolar F)) D (NormalizedExpansion D) R

def realizedFrameIdentities : Prop := ∀ (H D : Datum2) (φ : Matrix (Fin D.n) (Fin H.n) ℚ), isIrreducibleDatum H → (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) →
  ∃ q : ℚ, φᵀ * killingMatrix2 D.L ℚ * φ = q • killingMatrix2 H.L ℚ
def CongruenceLiftFixingCentralizer : Prop := ∀ (H D : Datum2) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) z M R, isBoundedDatum H R → isBoundedDatum D R → isIrreducibleDatum H → logT M R → ReducedFourVertexData R φ → hasBoundedCoords ℝ R z →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → ad D.L ℝ z * realMatrix φ = 0 → realMatrix φ *ᵥ H.y₀ + z ∈ D.X → ∃ Γ, GradingRep H Γ (F R) ∧
    ∀ γ ∈ Γ, ∃ γ' ∈ D.level2 M, castMap2 γ' * φ = φ * castMap2 γ ∧ ∀ t, ad D.L ℚ t * φ = 0 → castMap2 γ' *ᵥ t = t
def FiniteSetWeightedPullback : Prop := ForAllEmbeddedDomainCoordinates fun D D' α z M' R => ∃ Γ q k, GradingRep D Γ (F R) ∧ 0 < q ∧ q + k ≤ F R ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ G, D.IsHolomorphicAtIdentity G ∧
  (∀ y ∈ Ξ, G y ≠ 0) ∧ ∀ w f, D'.IsAutomorphicForm M' (q * w) f → coefficientSpace D Γ 1 (k * w) fun y => G y ^ w * f (realMatrix α *ᵥ y + z)
def FiniteSetPullbackReduction : Prop := BoundedIrreducibleDecomposition F → CongruenceLiftFixingCentralizer F → (∀ D R, isBoundedDatum D R → Has2 F D (NormalizedExpansion D) R) → FiniteSetWeightedPullback (hxPolar F)
def ProjectiveThetaImageInvariance : Prop := ForallBoundedForm F fun D R => ∀ B ≥ R, ∀ M w r (θ : _ → Fin r → ℂ), logT M B → w + r ≤ B → ExpansionTermIndex M w θ → Val F D B θ →
  coeffBound2 (F^[9] B) fun p => ∃ y ∈ D.X, NonzeroScalarProportional (θ y) p
def ThetaPairInvarianceReduction : Prop := FiniteSetWeightedPullback F → ProjectiveThetaImageInvariance F → ForAllEmbeddedDomainCoordinates fun D D' α z M' R => ∀ M w w' r r' (θ : _ → Fin r → ℂ) (θ' : _ → Fin r' → ℂ), BoundedFormData F D R → logT M R →
  w + r + w' + r' ≤ R → ExpansionTermIndex M w θ → ExpansionTermIndex M' w' θ' → Val F D R θ → Val F D' R θ' → coeffBound2 (hxPolar F R) (scaledThetaPairs D.X θ fun y => θ' (realMatrix α *ᵥ y + z))

def CompatibleLiftAtFixedPoint : Prop := scaleFactor5.ForAllExpansions fun {D} K k {_} θ => ∀ (σ : ℂ ≃+* ℂ) e α N a r (η : _ → Fin r → ℂ), ∀ c ∈ D.X, FormAlgebra D c α → IsCompactFactorProjection D e → 0 < N →
  3 ∣ N → ExpansionTermIndex N (k * a) η → σ Complex.I = Complex.I → (∀ i, σ (c i) = c i) → NonzeroScalarProportional (σ ∘ η c) (η c) → PreservesProjectiveImage σ η →
  HasScaledHomogeneousExpansion D (fun z => σ z = z) 1 η (hVertical D a θ) → HasScaledHomogeneousExpansion D (fun z => σ z = z) 1 η (hVertical D a (translateFamily D α k θ)) →
    ParameterFiberPair σ fun d => K.IsComponentwiseRelated d k θ θ ∧ ∃ t : ℂ, t ≠ 0 ∧ K.IsComponentwiseRelated d (k * a) η (t • η)
def CompatibleLiftsFromNormalizedTheta : Prop := ForallBoundedForm F fun D R => Has2 F D (NormalizedExpansion D) R → ∀ K Y, Condition F Y R → ∀ B ≥ R, ∀ N, logT N B → ∀ σ, IsTrivialOn (hxPolar (hxPolar F) B) σ →
  ParameterFiberPair σ (TaggedIndex (D := D) K Y N)
def BoundedFormProperty : Prop := ∀ D R, isBoundedDatum D R → BoundedFormData F D R ∧ Has2 F D (NormalizedExpansion D) R
def NormalizedThetaBoundsReduction : Prop := MonotoneWithAckermannLowerBound F → BoundedPeriodDichotomy F → ColumnsFromBoundedPeriods F → IrreducibleFormBounds F → SubFamilyStable F → BoundedIrreducibleDecomposition F → AdaptedPolynomialBasis F →
  (∀ G, MonotoneWithAckermannLowerBound G → (SubFamilyStable G → RankEmbeddingsFromSampling G) ∧ (AdaptedPolynomialBasis G → ColumnTransferFromRankEmbeddings G) ∧ BlockDiagonalFactorization G ∧ FaithfulEmbeddingsFromColumns G ∧ NormalizedThetaFromFaithful G) → BoundedFormProperty (hxPolar^[9] F)
def AutomorphicZilberPinkReduction : Prop := MonotoneWithAckermannLowerBound F → scaleFactor5.GenusTransferExists → scaleFactor5.LocalChartsExist → BoundedFormProperty F → BoundedIrreducibleDecomposition F → CongruenceLiftFixingCentralizer F →
  (∀ G, MonotoneWithAckermannLowerBound G → FiniteSetPullbackReduction G ∧ ProjectiveThetaImageInvariance G ∧ ThetaPairInvarianceReduction G ∧ CompatibleLiftsFromNormalizedTheta G ∧ GaloisDescentProperty G) → existsAdmissibleThetaChoice (hxPolar^[9] F)

end PureShimuraBounds2.ThetaCoordinateBounds
