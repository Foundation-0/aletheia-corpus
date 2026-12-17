/- Reading edition
Defines bounded projective values, coordinate systems and theta embeddings, and formulates
reductions from representation and decomposition hypotheses to admissible theta choices.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementPredicates
import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.SpecialPoints.I.IntegralClosureBoundStatement
import P.PureShimura.M.ModelValuationInterfaceStatements
import P.PureShimura.A.AnalyticAndGaloisHypotheses

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds
open PureShimura2 PureShimura2.Datum2 Matrix MvPolynomial Filter Topology
open Siegel2 (NonzeroScalarProportional)
open W (isIrreducibleDatum AdmissibleExtension domainComplexDimension reindexRat realSquareMatrix)
open SubdataAndModularForms (coefficientSpace GradingRep Span)
open scaleFactor5 (HasBoundedDuplicationModel LocalAlgebraicChart ExpansionTermIndex padicGL IsCompactFactorProjection ParameterFiberPair translateFamily)

def HasBoundedProjectiveCoords {κ : Type} (b : ℕ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, flagWeightsSatisfy b (s * x i)
section
variable (F : ℕ → ℕ) (D : Datum2) {κ : Type} {r : ℕ}
def fiberTranslationCentralizer (B : ℕ) (y : Vec2 D.n ℝ) : Prop := D.IsSpecialPoint y ∧ hasBoundedCoords ℝ B y
def Val (R : ℕ) (u : Vec2 D.n ℝ → κ → ℂ) : Prop := ∀ B ≥ R, ∀ y, fiberTranslationCentralizer D B y → HasBoundedProjectiveCoords (F B) (u y)
def LinearIndependentCoords (f : Vec2 D.n ℝ → κ → ℂ) : Prop := LinearIndependent ℂ fun i (y : D.X) => f y i
def Db [Fintype κ] (k : ℕ) (u : Vec2 D.n ℝ → κ → ℂ) : Prop := 0 < k ∧ ∀ j f, D.IsAutomorphicForm 3 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j
structure BoundedFormData (R : ℕ) : Prop where
  sd : isBoundedDatum D R
  dim : ∀ B ≥ R, ∀ Γ k n (f : _ → Fin n → ℂ), GradingRep D Γ B → (∀ i, coefficientSpace D Γ 1 k (f · i)) → LinearIndependentCoords D f → n ≤ F B * (k + 1) ^ domainComplexDimension D
  growthBound_scale : ∀ B ≥ R, ∀ Γ, ∀ k ≤ B, ∀ f, GradingRep D Γ B → coefficientSpace D Γ 1 k f → (∀ y, fiberTranslationCentralizer D (F B) y → f y = 0) → ∀ y ∈ D.X, f y = 0
  gen : ∀ B ≥ R, ∀ M, logT M B → congruenceGeneration D M (F B)
structure ModularEmbeddingData (B : ℕ) (Γ : Subgroup (IntGL D.n)) (k : ℕ) (u : Vec2 D.n ℝ → Fin r → ℂ) : Prop where
  sz : GradingRep D Γ (F B) ∧ k + r ≤ F B ∧ Val F D B u
  coordForm : (∀ i, coefficientSpace D Γ 1 k (u · i)) ∧ Db D k u
  sep : ∀ x ∈ D.X, ∀ x' ∈ D.X, NonzeroScalarProportional (u x) (u x') → ∃ γ ∈ Γ, x' = act2 γ x
def HasCoordinateColumns (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, logT M B → ∃ Γ ≤ D.level2 M, ∃ k r u, ModularEmbeddingData (r := r) F D B Γ k u
def IndependentExpansion (M w : ℕ) {r : ℕ} (η : Vec2 D.n ℝ → Fin r → ℂ) : Prop := LinearIndependentCoords D η ∧ PureShimura2.HasLocalProductExpansion.LaurentPoly D M η w
def Has2 (P : ∀ (_ _ : ℕ) {r : ℕ}, (Vec2 D.n ℝ → Fin r → ℂ) → Prop) (R : ℕ) : Prop := ∀ B ≥ R, ∀ M m, logT M B → 0 < m → m ≤ B →
  ∃ (w r : ℕ) (η : _ → Fin r → ℂ), m ∣ w ∧ w + r ≤ F B ∧ P M w η ∧ Val F D B η
def FormAlgebra (c : Vec2 D.n ℝ) (α : SquareMatrix D.n ℚ) : Prop := padicGL D α ∧ realSquareMatrix α ∈ W.FrameworkConditions D ∧ reindexRat α c = c ∧ ∃ (O : ValuationSubring ℂ) (π : ℂ), π ≠ 0 ∧
  O.valuation π < 1 ∧ LinearMap.range (D.pm c).mulVecLin ≤ ⨆ l, ⨆ _ : O.valuation l = O.valuation π,
    Module.End.eigenspace (scaleFactor5.ratMatrixToComplex D α).mulVecLin l
def FixedPointSamplingData (R : ℕ) : Prop := ∃ t, ∀ B ≥ R, (∀ Γ, ∀ k ≤ B, ∀ f, GradingRep D Γ B → coefficientSpace D Γ 1 k f → (∀ l y, SubdataAndModularForms.HasCompatibleGaloisLift D (F B) t l → reindexRat l y = y →
    W.SubFamily D (F B) y → f y = 0) → ∀ y ∈ D.X, f y = 0) ∧ ∀ M, logT M B → ∃ w, (∀ r (z : _ → Fin r → ℂ), LinearIndependentCoords D z → Span D D.X (D.IsAutomorphicForm M w) z →
  W.CoordinateRankEmbedding D M w z (F B)) ∧ ∀ B' ≥ B, ∃ (r : ℕ) (z : _ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependentCoords D z ∧ Span D D.X (D.IsAutomorphicForm M w) z ∧ w' ≤ F B ∧
    ModularFunctionBounds.IsNonvanishingForm2 D (D.level2 M) w' v ∧ ∀ l y, SubdataAndModularForms.HasCompatibleGaloisLift D B' t l → reindexRat l y = y → W.SubFamily D B' y → v y ≠ 0 → HasBoundedProjectiveCoords (F B') (z y)
def HasBoundedRankEmbeddings (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, logT M B → ∃ (w r : ℕ) (z : _ → Fin r → ℂ), W.CoordinateRankEmbedding D M w z (F B) ∧ Val F D B z
def HasScaledHomogeneousExpansion (K : ℂ → Prop) (j : ℕ) (η : Vec2 D.n ℝ → Fin r → ℂ) (f : Vec2 D.n ℝ → κ → ℂ) : Prop := ∃ (t : ℂ) (P : κ → MvPolynomial (Fin r) ℂ),
  t ≠ 0 ∧ ∀ i, (P i).IsHomogeneous j ∧ (∀ m, K ((P i).coeff m)) ∧ ∀ y ∈ D.X, f y i = t * eval (η y) (P i)
def hVertical (a : ℕ) (θ : Vec2 D.n ℝ → κ → ℂ) (y : Vec2 D.n ℝ) (I : Fin a → κ) : ℂ := ∏ l, θ y (I l)
end
variable (F : ℕ → ℕ)

def PeriodRepresentationDichotomy : Prop := ∀ D R, isBoundedDatum D R → isIrreducibleDatum D → (∃ g m, Nonempty (HermitianTransfer.PeriodRepresentation D.L D.y₀ g m)) ∨
  ∃ D' ι, isBoundedDatum D' (F R) ∧ isIrreducibleDatum D' ∧ ReducedFourVertexData (F R) ι ∧ AdmissibleExtension D D' ι (F R) (F R) ∧ FixedPointSamplingData F D' (F R)
def ColumnsFromPeriodRepresentation : Prop := ∀ D R, isBoundedDatum D R → isIrreducibleDatum D → (∃ g m, Nonempty (HermitianTransfer.PeriodRepresentation D.L D.y₀ g m)) → HasCoordinateColumns F D R
def IrreducibleFormBounds : Prop := ∀ D R, isBoundedDatum D R → isIrreducibleDatum D → BoundedFormData F D R
def SubFamilyStable : Prop := ∀ D R y, isBoundedDatum D R → W.SubFamily D R y → (∃ γ ∈ D.level2 3, fiberTranslationCentralizer D (F R) (act2 γ y)) ∧
  ∀ α, D.EquivariantBasisChanges D α → ReducedFourVertexData R α → ReducedFourVertexData R α⁻¹ → W.SubFamily D (F R) (reindexRat α y)
def BoundedIrreducibleDecomposition : Prop := ∀ D R, isBoundedDatum D R → ∃ (m : ℕ) (E : Fin m → Datum2) (π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ)
  (ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ), (∀ j, isBoundedDatum (E j) (F R) ∧ isIrreducibleDatum (E j) ∧ ReducedFourVertexData (F R) (π j) ∧ ReducedFourVertexData (F R) (ι j) ∧ D.Hom (E j) (π j) ∧
    π j * ι j = 1 ∧ ∀ i, i ≠ j → π i * ι j = 0) ∧ ∀ y ∈ D.X, ∑ j, reindexRat (ι j * π j) y = y

def HomogeneousEquationDegreeCutoff : Prop := ∀ (e Δ : ℕ) (Y κ : Type) [Fintype κ] (X : Set Y) (z : Y → κ → ℂ), let V := fun P => ∀ y ∈ X, eval (z y) P = 0
  (∀ j j' (P P' : MvPolynomial κ ℂ), P.IsHomogeneous j → P'.IsHomogeneous j' → V (P * P') → V P ∨ V P') →
  (∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, (P i).IsHomogeneous j) → LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) →
    n ≤ Δ * (j + 1) ^ e) → (∃ L : Matrix (Fin (e + 1)) κ ℂ, W.IsNondegenerate2 X fun y => L *ᵥ z y) → ∀ x,
  (∀ j ≤ Δ * (e + 1) ^ e, ∀ P, P.IsHomogeneous j → V P → eval x P = 0) → ∀ j P, P.IsHomogeneous j → V P → eval x P = 0
def LinearDescentOfTrivialTorsionFiber : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) x, ScaleAtLeast65536 R → Fintype.card σ ≤ R → coeffBound2 R S → S x →
  (∀ᶠ x' in 𝓝[≠] x, ¬ S x') → hasBoundedCoords ℂ (A 15 R) x
def AnalyticDilationRigidity : Prop := ∀ (n : ℕ) (l : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) (O : ValuationSubring ℂ) (π a : ℂ), π ≠ 0 → O.valuation π < 1 →
  (∀ i, O.valuation (l i) = O.valuation π) → AnalyticAt ℂ f 0 → (∀ᶠ v in 𝓝 0, f (l * v) = a * f v) →
  (a = 1 → ∀ᶠ v in 𝓝 0, f v = f 0) ∧ (O.valuation a = O.valuation π → ∀ᶠ v in 𝓝 0, f v = fderiv ℂ f 0 v)
def GlobalProportionalityOfForms : Prop := ∀ (D : Datum2) Γ Y k r (a b : _ → Fin r → ℂ), GradingRep D Γ Y → (∀ i, coefficientSpace D Γ 1 k (a · i) ∧ coefficientSpace D Γ 1 k (b · i)) → Db D k b →
  (∀ y ∈ D.X, ∀ i j, a y i * b y j = a y j * b y i) → ∃ t : ℂ, ∀ y ∈ D.X, a y = t • b y
def ColumnIntegralityAndRationality : Prop := ∀ G (D : Datum2) B Γ k r (u : _ → Fin r → ℂ) j f, ModularEmbeddingData G D B Γ k u → coefficientSpace D Γ 1 (k * j) f → W.Int D.X Set.univ j f u ∧
  ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (u y) Q ≠ 0) ∧
    ∀ y ∈ D.X, f y * eval (u y) Q = eval (u y) P
def BoundedContractingStabilizers : Prop := ∀ D R c, isBoundedDatum D R → fiberTranslationCentralizer D R c → ∃ α, ReducedFourVertexData (F R) α ∧ ReducedFourVertexData (F R) α⁻¹ ∧ FormAlgebra D c α

def ForallBoundedForm (P : ∀ D : Datum2, ℕ → Prop) : Prop := ∀ D R, BoundedFormData F D R → P D R
def RankEmbeddingsFromSampling : Prop := ForallBoundedForm F fun D R => FixedPointSamplingData F D R → HasBoundedRankEmbeddings (hxPolar F) D R
def ColumnTransferFromRankEmbeddings : Prop := ∀ D D' ι R, isBoundedDatum D R → isBoundedDatum D' R → isIrreducibleDatum D → isIrreducibleDatum D' → ReducedFourVertexData R ι → AdmissibleExtension D D' ι R R → HasBoundedRankEmbeddings F D' R → HasCoordinateColumns (hxPolar F) D R
def BlockDiagonalFactorization : Prop := BoundedIrreducibleDecomposition F → AdaptedPolynomialBasis F → (∀ D R, isBoundedDatum D R → isIrreducibleDatum D → BoundedFormData F D R ∧ HasCoordinateColumns F D R) → ∀ D R, isBoundedDatum D R → BoundedFormData (hxPolar F) D R ∧ HasCoordinateColumns (hxPolar F) D R
def FaithfulEmbeddingsFromColumns : Prop := ForallBoundedForm F fun D R => HasCoordinateColumns F D R → Has2 (hxPolar F) D (IndependentExpansion D) R
def BoundedFormExpansion : Prop := ForallBoundedForm F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) j s (f : _ → Fin s → ℂ), logT M B → w + r + j + s ≤ B → IndependentExpansion D M w η →
  Val F D B η → (∀ i, D.IsAutomorphicForm M (w * j) (f · i)) → Db D (w * j) f → Val F D B f → HasScaledHomogeneousExpansion D (flagWeightsSatisfy (hxPolar F B)) j η f
def BoundedWronskianPowerExpansion : Prop := ForallBoundedForm F fun D R => Has2 F D (IndependentExpansion D) R → ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) β, logT M B → w + r ≤ B → IndependentExpansion D M w η →
  Val F D B η → W.ExpansionTermIndex D β → HasScaledHomogeneousExpansion D (flagWeightsSatisfy (hxPolar F B)) (w * (domainComplexDimension D + 1) + 1) η fun y I => W.directionalJetDet D β (fun x => η x ∘ I) y ^ w
def SingletonBaseCriterion : Prop := ∀ (D : Datum2) M w r (η : _ → Fin r → ℂ) (T : Finset (Fin r)), 0 < M → 3 ∣ M → IndependentExpansion D M w η →
  (∀ i ∈ T, EntrywiseAnalyticAt.Control D w (η · i)) → (∀ y ∈ D.X, ∃ i ∈ T, η y i ≠ 0) → D.Base M η (T.image ({·}))
def ThetaSystemsFromFaithfulEmbeddings : Prop := ForallBoundedForm F fun D R => Has2 F D (IndependentExpansion D) R → Has2 (hxPolar (hxPolar F)) D ExpansionTermIndex R

def ForAllEmbeddedDomainCoordinates (P : ∀ (D D' : Datum2) (_ : Matrix (Fin D'.n) (Fin D.n) ℚ) (_ : Vec2 D'.n ℝ), ℕ → ℕ → Prop) : Prop :=
  ∀ D D' α z M' R, isBoundedDatum D R → isBoundedDatum D' R → logT M' R → ReducedFourVertexData R α → hasBoundedCoords ℝ R z → SymplecticGrowth D D' α z → P D D' α z M' R
def BoundedResidueBasisDegree : Prop := ForAllEmbeddedDomainCoordinates fun D D' α z M' R => ∃ Γ, GradingRep D Γ (F R) ∧ ∀ γ ∈ Γ, ∃ γ' ∈ D'.level2 M', act2 γ' z = z ∧
  ∀ y ∈ D.X, ∀ x, reindexRat (castMap2 γ' * α - α * castMap2 γ) (ad D.L ℝ y *ᵥ x) = 0
def WeightedAffinePullback : Prop := ForAllEmbeddedDomainCoordinates fun D D' α z M' R => ∃ Γ q k G, GradingRep D Γ (F R) ∧ 0 < q ∧ q + k ≤ F R ∧ (∃ y ∈ D.X, G y ≠ 0) ∧ D.IsHolomorphicAtIdentity G ∧
  ∀ w f, D'.IsAutomorphicForm M' (q * w) f → coefficientSpace D Γ 1 (k * w) fun y => G y ^ w * f (realMatrix α *ᵥ y + z)
def BoundedDenominator : Prop := WeightedAffinePullback F → ForAllEmbeddedDomainCoordinates fun D D' α z M' R => ∀ M w w' r r' (θ : _ → Fin r → ℂ) (θ' : _ → Fin r' → ℂ), BoundedFormData F D R → logT M R →
  w + r + w' + r' ≤ R → ExpansionTermIndex M w θ → ExpansionTermIndex M' w' θ' → Val F D R θ → Val F D' R θ' → coeffBound2 (hxPolar F R) (scaledThetaPairs D.X θ fun y => θ' (realMatrix α *ᵥ y + z))

def LocalLogApproximationAndSeparation : Prop := ∀ (D : Datum2) M k r (θ : _ → Fin r → ℂ), 0 < M → 3 ∣ M → ExpansionTermIndex M k θ → ∀ y ∈ D.X, ∀ O ∈ 𝓝[D.X] y, ∀ᶠ p in 𝓝 (θ y),
  (∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous j → (∀ x ∈ D.X, eval (θ x) P = 0) → eval p P = 0) → ∃ x ∈ O, NonzeroScalarProportional (θ x) p
def PreservesProjectiveImage {D : Datum2} {κ : Type} (σ : ℂ ≃+* ℂ) (η : Vec2 D.n ℝ → κ → ℂ) : Prop :=
  ∀ y ∈ D.X, (∃ x ∈ D.X, NonzeroScalarProportional (σ ∘ η y) (η x)) ∧ ∃ x ∈ D.X, NonzeroScalarProportional (σ ∘ η x) (η y)
def ConnectedChartLiftExtension : Prop := scaleFactor5.ForAllExpansions fun {D} K k {_} θ => ∀ (c : HasBoundedDuplicationModel D) θ' S, scaleFactor5.PolynomialAction D S → IsPreconnected S → c.y' ∈ S → K.IsComponentwiseRelated c k θ θ' → PreservesProjectiveImage c.σ θ →
  (∀ x ∈ S, (∀ i, scaleFactor5.isChartAnalyticAt D (θ' · i) x) ∧ (∃ y ∈ D.X, NonzeroScalarProportional (θ' x) (θ y)) ∧ ∃ I : _ → _, LinearGroup.chartJetDet K.toThetaCoordinateChange (fun i y => θ' y (I i)) x ≠ 0) →
  ∀ x ∈ S, ∀ y ∈ D.X, NonzeroScalarProportional (θ' x) (c.σ ∘ θ y) → ∃ d : HasBoundedDuplicationModel D, d.y = y ∧ scaleFactor5.FieldInequalityAt K k θ θ' c.σ x d
def GaloisConsistency : Prop := scaleFactor5.ForAllExpansions fun {D} K k {_} θ => ∀ (σ : ℂ ≃+* ℂ) e α N a r (η : _ → Fin r → ℂ), D.IsSpecialPoint D.y₀ → FormAlgebra D D.y₀ α → IsCompactFactorProjection D e → 0 < N →
  3 ∣ N → ExpansionTermIndex N (k * a) η → σ Complex.I = Complex.I → (∀ i, σ (D.y₀ i) = D.y₀ i ∧ ∀ j, σ (e i j) = e i j) → NonzeroScalarProportional (σ ∘ η D.y₀) (η D.y₀) →
  PreservesProjectiveImage σ η → HasScaledHomogeneousExpansion D (fun z => σ z = z) 1 η (hVertical D a θ) →
  HasScaledHomogeneousExpansion D (fun z => σ z = z) 1 η (hVertical D a (translateFamily D α k θ)) → ParameterFiberPair σ fun c => K.IsComponentwiseRelated c k θ θ ∧ ∃ t : ℂ, t ≠ 0 ∧ K.IsComponentwiseRelated c (k * a) η (t • η)
structure depth4 (D : Datum2) where
  w : ℕ → ℕ
  r : ℕ → ℕ
  η : ∀ M, Vec2 D.n ℝ → Fin (r M) → ℂ
  bs : ∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ ExpansionTermIndex M (w M) (η M)
def TaggedIndex {D : Datum2} (K : LocalAlgebraicChart D) (Y : depth4 D) (N : ℕ) (c : HasBoundedDuplicationModel D) : Prop := K.IsComponentwiseRelated c (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ M, 3 ∣ M → M ∣ N → ∃ t : ℂ, t ≠ 0 ∧
  ∀ γ ∈ D.level2 3, ∀ i, K.J c (Y.w M) (EntrywiseAnalyticAt.certificateBoxes D γ (Y.w M) (Y.η M · i)) (t • EntrywiseAnalyticAt.certificateBoxes D γ (Y.w M) (Y.η M · i))
def Condition {D : Datum2} (Y : depth4 D) (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, logT M B → Y.w M + Y.r M ≤ F B ∧ Val F D B (Y.η M)
def IsTrivialOn (b : ℕ) (σ : ℂ ≃+* ℂ) : Prop := ∀ z, flagWeightsSatisfy b z → σ z = z
def CompatibleLiftsFromThetaSystems : Prop := ForallBoundedForm F fun D R => D.IsSpecialPoint D.y₀ → Has2 F D ExpansionTermIndex R → ∀ K Y, Condition F Y R → ∀ B ≥ R, ∀ N, logT N B → ∀ σ, IsTrivialOn (hxPolar (hxPolar F) B) σ → ParameterFiberPair σ (TaggedIndex (D := D) K Y N)
def GaloisDescentProperty : Prop := ForallBoundedForm F fun D R => ∀ K Y, (∀ B ≥ R, ∀ N, logT N B → ∀ σ, IsTrivialOn (F B) σ → ParameterFiberPair σ (TaggedIndex (D := D) K Y N)) → ∃ C : D.ThetaFamilyData,
  C.r = Y.r ∧ C.θ ≍ Y.η ∧ ∀ B ≥ R, ∀ M, logT M B → flagWeightsSatisfy (hxPolar F B) (C.ζ M) ∧ ∀ T ∈ C.𝒯 M, T.card = 1
def ThetaBasepointChange : Prop := ∀ (D : Datum2) c (h : c ∈ periodPoints2 D.L) (C : ThetaFamilyData ⟨D.n, D.L, c, h⟩), c ∈ D.X → ∃ (C' : D.ThetaFamilyData) (e : C'.r = C.r), C'.ζ = C.ζ ∧ C'.𝒯 ≍ C.𝒯 ∧
  ∀ M, 0 < M → 3 ∣ M → ‖C'.θ M D.y₀‖ = 1 ∧ (∀ y ∈ D.X, NonzeroScalarProportional (C'.θ M y) (C.θ M y ∘ Fin.cast (congrFun e M))) ∧
    ∀ k, ExpansionTermIndex M k (C.θ M) → ExpansionTermIndex M k (C'.θ M)
def uniformFromCore : Prop := MonotoneWithAckermannLowerBound F → PeriodRepresentationDichotomy F → ColumnsFromPeriodRepresentation F → IrreducibleFormBounds F → BoundedIrreducibleDecomposition F → AdaptedPolynomialBasis F → WeightedAffinePullback F → (∀ G, MonotoneWithAckermannLowerBound G → F ≤ G → RankEmbeddingsFromSampling G ∧ ColumnTransferFromRankEmbeddings G ∧ BlockDiagonalFactorization G ∧ FaithfulEmbeddingsFromColumns G ∧ ThetaSystemsFromFaithfulEmbeddings G ∧ BoundedDenominator G ∧
  CompatibleLiftsFromThetaSystems G ∧ GaloisDescentProperty G) → ThetaBasepointChange → existsAdmissibleThetaChoice (hxPolar^[20] F)
def PeriodCoordinatesSatisfyDomain : Prop := ∀ (D : Datum2) R M w r (θ : _ → Fin r → ℂ) β algElem, isBoundedDatum D R → logT M R → w + r ≤ R → ExpansionTermIndex M w θ → W.ExpansionTermIndex D β → flagWeightsSatisfy R algElem → coeffBound2 R (scaledThetaPairs D.X θ θ) →
  HasScaledHomogeneousExpansion D (flagWeightsSatisfy R) (w * (domainComplexDimension D + 1) + 1) θ (fun y I => W.directionalJetDet D β (fun x => θ x ∘ I) y ^ w) → ∃ (s : ℕ) (ϑ : Fin s → _) (ζ : ℂ) (P : Fin s → MvPolynomial (Fin r) ℂ),
    ImportedModel D.L D.y₀ ϑ M (A 20 R) ζ ∧ algElem ∈ IntermediateField.adjoin ℚ {ζ} ∧ (∀ i, productCoeff (A 1 R) (P i)) ∧
      ∀ y B, IsAdaptedFrame2 D.L D.y₀ y B → NonzeroScalarProportional (fun i => eval (θ y) (P i)) (ϑ · B)

end PureShimuraBounds2.ThetaCoordinateBounds
