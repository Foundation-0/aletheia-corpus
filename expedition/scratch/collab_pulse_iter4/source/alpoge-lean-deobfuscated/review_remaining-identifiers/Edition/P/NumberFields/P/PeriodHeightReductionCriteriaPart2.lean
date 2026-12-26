/- Reading edition
Defines height scales, small polynomial relation criteria, exceptional point exclusion,
and implications connecting local place estimates to logarithmic Jacobian height bounds.
-/

import P.Vojta.U.UnramifiedPeriodReductionFrameworkPart2
import P.Vojta.A.AuxiliaryTowerCriterionAssemblyPart2
import P.Vojta.D.DifferentialModelAssemblyPart2
import P.Vojta.P.PolynomialRelationsAndTowerHeightsPart2
import P.Vojta.L.LogFormChartsAndHeightApplicationsPart2
import P.NumberFields.I.IntegralScalingFromIdealPlaceBoundsPart2
import P.NumberFields.P.PolylogSpecializationStatements

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2
open MvPolynomial NumberField Module Height ArithmeticCore.V HeightElimination
open StatementData (ht)
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open ArithmeticCore.V.AuxiliaryTower (FrameExponentData StageSizeCondition)
open ArithmeticCore.V.SmallHeight (Frames2 scale_transfer_props IsOpenLocusPoint FiberTranscendenceDegreeLt Dominates2)

def logDegreeDiscScale (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ := (1 + Real.log (finrank ℚ F)) ^ B + logRootDiscriminant F

def SmallHeightRelationBound {γ σ ν ζ φ : Type} (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (e : ℕ) (δ C : ℝ) : Prop :=
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    logDegreeDiscScale B F ≤ ρ * J → VanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → evaluationHom2 c t 𝒜.D ≠ 0 → evalCoeffPoly c t ϑ 𝒜.W = 0 → (∀ f, evalCoeffPoly c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (evalCoeffPoly c t ϑ (𝒜.z (b w) i) / evaluationHom2 c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (evalCoeffPoly c t ϑ (𝒜.z (a v) i) / evaluationHom2 c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ negativeLocalLogSum (fun f => evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) a b →
    HasBoundedRelation e (r * J) fun l => t (.inl l)

def RepresentationRelationsHold (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.Unramified2 I → 𝒜.HasBoundedCoordDualDecomposition I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, SmallHeightRelationBound 𝒜 I e δ C

def ramifiedPlaceUniformizerBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ logHouse u ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F + 2 * fieldConstant2 F ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A

def archimedeanPlacementBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : InfinitePlace F → ℝ), (∀ w, 0 ≤ n w) →
  ∃ u : F, ht u ≤ (∑ w : InfinitePlace F, w.mult * n w) / finrank ℚ F + 4 * fieldConstant2 F ∧
    ∀ w : InfinitePlace F, n w + 1 ≤ -Real.log (w u) ∧ -Real.log (w u) ≤ n w + 3

def AuxiliaryTowerChoice : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (l D c W A : ℕ), 0 < A →
  ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → FrameExponentData Φ B s) (b' : FinitePlace F → FrameExponentData Φ B s),
      (∀ j, ht (u j : F) ≤ 3 * ∑ f, ht (v f) + 4 * fieldConstant2 F) ∧
      (∀ w, (a' w).Admissible3 l c W A ∧ ∀ i, w ((a' w).expTower 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).Admissible3 l c W A ∧ ∀ i, w ((b' w).expTower 𝓜 v u i) ≤ 1) ∧
      l * placeLogSum (fun β => (v (𝓜.twistedBlock β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * (3 * (∑ f, logHeight₁ (v f)) / A + 3 * finrank ℚ F) ≤
        negativeLocalLogSum (fun κ : FrameExponentData Φ B s => κ.evalFrameMonomial 𝓜 l D v u) a' b'

def towerBoundedRelationCriterion : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    ModelRelationsHold 𝓜 I → HasCoordinateWitnesses 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e : ℕ,
    ∀ (𝒞 : Set (FrameExponentData Φ B s)) (l D p₀ : ℕ) (C' : ℝ), 𝒞.Finite → StageSizeCondition 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
      (a : InfinitePlace F → FrameExponentData Φ B s) (b : FinitePlace F → FrameExponentData Φ B s),
      logDegreeDiscScale B' F ≤ ρ * J → VanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
      (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → evaluationHom2 c t 𝓜.dl ≠ 0 → evalCoeffPoly c t ϑ 𝓜.W = 0 →
      (∀ f, evaluationHom2 c t 𝓜.dl * v f = evalCoeffPoly c t ϑ (𝓜.el f)) →
      (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).expTower 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).expTower 𝓜 v u i) ≤ 1) →
      finrank ℚ F * J ≤ negativeLocalLogSum (fun κ : FrameExponentData Φ B s => κ.evalFrameMonomial 𝓜 l D v u) a b → HasBoundedRelation e (r * J) t

def SmallAuxPolynomialOfPlaceLogJacobianSum : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → ModelRelationsHold 𝓜 I → HasCoordinateWitnesses 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), logDegreeDiscScale B' F ≤ ρ * J →
      VanishesOnIdeal I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
      evaluationHom2 c t 𝓜.dl ≠ 0 → evalCoeffPoly c t ϑ 𝓜.W = 0 → (∀ f, evaluationHom2 c t 𝓜.dl * v f = evalCoeffPoly c t ϑ (𝓜.el f)) →
      ∀ a b, δ * finrank ℚ F * J ≤ placeLogSum (fun β => (v (𝓜.twistedBlock β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
        HasBoundedRelation e (r * J) t

def TransferCertificate : Prop := ∀ (X : DerivationFrame), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, logJacobianDet X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ,
      ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B' : ℕ, ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 X.K F) (J : ℝ),
        (∀ g ∈ G, g ∈ z.A) → logDegreeDiscScale B' F ≤ ρ * J → (∀ y ∈ S, ht (z.val y) ≤ ρ * J) →
        (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * finrank ℚ F * J ≤ placeLogSum (fun β => z.val (logJacobianDet X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
        HasBoundedRelation e (c * J) fun i => z.val (X.T i)

section Descent
variable {P : StatementData.Pair} (𝒰 : Frames2 P)
def IsExceptionalPoint (ε ρ : ℝ) (B : ℕ) {F : Type} [Field F] [NumberField F] (z : RationalPoint2 P.K F) : Prop :=
  logDegreeDiscScale B F ≤ ρ * scale_transfer_props P z ∧ ∃ a b, ε * logHeight (fun i => z.val (P.x i)) <
    placeLogSum (fun β => z.val (P.logJacobian2 (𝒰.u β))) (fun β i => z.val (𝒰.u β i)) a b
def ExcludesExceptionalPoints (ε : ℝ) {γ : Type} (I : Ideal (MvPolynomial (γ ⊕ 𝒰.Index2) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.Index2) ℤ) : Prop :=
  ∃ G : Finset P.K, ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F) (c : γ → F),
    (∀ g ∈ G, g ∈ z.A) → (∀ j, ht (c j) ≤ ρ * scale_transfer_props P z) → IsOpenLocusPoint I h c (fun i => z.val (𝒰.gen i)) →
    ¬ IsExceptionalPoint 𝒰 ε ρ B z
def FiberExclusionBound (ε : ℝ) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.Index2) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.Index2) ℤ),
    FiberTranscendenceDegreeLt I h s → ExcludesExceptionalPoints 𝒰 ε I h
end Descent

def SmallHeightPolynomialRelation : Prop := ∀ (P : StatementData.Pair) (𝒰 : Frames2 P), ∀ ε > (0 : ℝ), ∀ (γ : Type) [Fintype γ]
  (X : DerivationFrame) (c : γ → X.K) (ι : P.K →+* X.K) (T₀ : Fin X.s → P.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = ι ∘ T₀ →
  IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen))) = ⊤ →
    ∃ (G₀ : Finset P.K) (G : Finset X.K) (e : ℕ), ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ,
      ∀ (F : Type) [Field F] [NumberField F] (z₀ : RationalPoint2 P.K F) (z : RationalPoint2 X.K F),
        (∀ g ∈ G₀, g ∈ z₀.A) → (∀ g ∈ G, g ∈ z.A) → (∀ i, z.val (ι (𝒰.gen i)) = z₀.val (𝒰.gen i)) →
        (∀ j, ht (z.val (c j)) ≤ ρ * scale_transfer_props P z₀) → IsExceptionalPoint 𝒰 ε ρ B z₀ →
          HasBoundedRelation e (η * scale_transfer_props P z₀) fun i => z.val (X.T i)
def PrimeFiberExclusionStep : Prop := ∀ (P : StatementData.Pair) (𝒰 : Frames2 P), ∀ ε > (0 : ℝ), ∀ s : ℕ,
  FiberExclusionBound 𝒰 ε s → ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.Index2) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.Index2) ℤ), I.IsPrime → Dominates2 I 𝒰.gen → h ∉ I → FiberTranscendenceDegreeLt I h (s + 1) →
      ∃ h' ∉ I, ExcludesExceptionalPoints 𝒰 ε I h'
def AllFiberExclusionBounds : Prop := ∀ (P : StatementData.Pair) (𝒰 : Frames2 P), ∀ ε > (0 : ℝ), ∀ s : ℕ, FiberExclusionBound 𝒰 ε s
def LogJacobianHeightBound3 : Prop := ∀ (P : StatementData.Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.logJacobian2 (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ (G : Finset P.K) (B' : ℕ), ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F), (∀ g ∈ G, g ∈ z.A) →
      (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        placeLogSum (fun β => z.val (P.logJacobian2 (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * parameterBound4 B' F

def heightScaleProperties : Prop := ∀ (F : Type) [Field F] [NumberField F], logDegreeDiscScale 1 F = fieldConstant2 F ∧
  ∀ B : ℕ, 1 ≤ logDegreeDiscScale B F ∧ parameterBound4 B F = B * logDegreeDiscScale B F ∧ ∀ B', B ≤ B' → logDegreeDiscScale B F ≤ logDegreeDiscScale B' F
def MainTheorem : Prop := PeriodRepresentation.rootDerivativePowerSumExistence → PeriodRepresentation.TrivialReductionExists → PeriodRepresentation.auxiliaryChartRepresentationStatement → RepresentationRelationsHold (· = 1) →
  RepresentationRelationsHold fun _ => True
def ramifiedUniformizerReduction : Prop := fractionalIdealApproximation → ramifiedPlaceUniformizerBound
def archimedeanBoundOfPlacement : Prop := fractionalIdealPlaceBounds → archimedeanPlacementBound
def auxiliaryPlaceSumReduction : Prop := AuxiliaryTower.selectedPlaceHeightBound → AuxiliaryTower.finitePlaceNormPowerStatement → AuxiliaryTower.localTowerNormalizationStatement → ramifiedPlaceUniformizerBound → archimedeanPlacementBound →
  AuxiliaryTowerChoice
def towerBoundedRelationReduction : Prop := heightScaleProperties → WittConstruction.FamilyEliminationBounds → AuxiliaryTower.Auxiliary11 → AuxiliaryTower.selectedPlaceHeightBound →
  (RepresentationRelationsHold fun _ => True) → towerBoundedRelationCriterion
def ModelReductionStep : Prop := heightScaleProperties → AuxiliaryTower.uniformTowerWittPolynomialStatement → towerBoundedRelationCriterion → AuxiliaryTower.boundedTowerDataFiniteStatement → AuxiliaryTowerChoice → SmallAuxPolynomialOfPlaceLogJacobianSum
def TransferPerDegreeGate : Prop := heightScaleProperties → Derivations2.HasDerivationFrameModel → SmallAuxPolynomialOfPlaceLogJacobianSum → TransferCertificate
def SmallRelationFromTransfer : Prop := heightScaleProperties → SmallHeight.GeneratedFieldHeightBound → SmallHeight.HeightProductStatement → SmallHeight.numberFieldTransferStatement →
  JacobianContractionBound → TransferCertificate → SmallHeightPolynomialRelation
def PrimeExclusionFromSmallRelation : Prop := heightScaleProperties → SmallHeight.OpenLocusPointLifting → SmallHeight.OpenLocusAlgebraicityTransfer →
  SmallHeight.AlgebraicDependenceTransfer → SmallHeight.GenericDerivationFrameExistence → SmallHeightPolynomialRelation → PrimeFiberExclusionStep
def FiberExclusionInduction : Prop := heightScaleProperties → PrimeFiberExclusionStep → AllFiberExclusionBounds
def JacobianHeightFromFiberExclusion : Prop := heightScaleProperties → SmallHeight.GeneratedFieldHeightBound → SmallHeight.HeightProductStatement → SmallHeight.PlaceLogJacobianBound → AllFiberExclusionBounds →
  LogJacobianHeightBound3
def HeightEstimateOfChartAndJacobianBounds : Prop := heightRecursionProperties → importedCharts.LogFormChartCover → importedCharts.LocalBoundsFromChartCover → importedCharts.HeightBoundFromLocalEstimates →
  importedCharts.TruncatedCountProperties → LogJacobianHeightBound3 → polylogSpecializationBound
def BoundOfDiscriminantAndHeightEstimates : Prop := heightRecursionDiscriminantBound → polylogSpecializationBound → MainPeriodBound

end ArithmeticCore.NumberFields.Constants2
