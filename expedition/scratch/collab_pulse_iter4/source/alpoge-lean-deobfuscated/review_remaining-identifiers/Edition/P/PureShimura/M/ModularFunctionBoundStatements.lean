/- Reading edition
States the analytic and arithmetic inputs on modular-type functions, such as
approximation, norm comparison, linear dependence, bounded bases and subdatum
constructions, and records which inputs imply each statement.
-/

import P.PureShimura.T.ThetaPeriodMapFrameworkStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds
open Matrix Complex
open W hiding forAllCoordinateEmbeddings hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open SubdataAndModularForms hiding BoundedThetaSetupExists ModularApproximation existsGradedFamily boundedHeightBasis uniformFromCore boundedSubdatumTransfer
open Siegel2 (CoordinateFamily MatrixFamily EventuallyOnPositiveMultiples)

def IsPositiveDefiniteAt {D : Datum2} {m : ℕ} (ρ : Fin D.n → SquareMatrix m ℚ) (ψ : SquareMatrix m ℚ) (z : SquareMatrix m ℝ) (y : Vec2 D.n ℝ) : Prop :=
  (realSquareMatrix ψ * NormedSpace.exp ((Real.pi / 2) • ((2 : ℝ) • ∑ k, y k • realSquareMatrix (ρ k) + z))).PosDef
def GlobalPositivityFromOnePoint : Prop := ∀ D m ρ ψ a y z t e, GaussianFiltrationData (D := D) (m := m) ρ ψ a y z t e → IsPositiveDefiniteAt ρ ψ z y
def BoundedThetaSetupExists : Prop := ∀ (D : Datum2) (α : SquareMatrix D.n ℚ) (q : ℕ), isIrreducibleDatum D → D.EquivariantBasisChanges D α → q.Coprime 3 →
  IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → realSquareMatrix α ∈ FrameworkConditions D
def MainReduction3 : Prop := ∀ D, isIrreducibleDatum D → ∃ (J : _) (m : ℕ) (A : SquareMatrix m ℤ) (e f : _), BoundedRepresentation D J A e f
def ReductionToMain : Prop := Lie.boundedFullFrameExists → MainReduction3
def ThetaSetupFromQuantitativeBounds : Prop := MainReduction3 → CongruenceZariskiDensity → boundedRepresentatives → BoundedThetaSetupExists ∧ SubdataAndModularForms.BoundedThetaSetupExists

section
variable (D : Datum2) (y₀ : Vec2 D.n ℝ) (t : Fin 2 → SquareMatrix D.n ℚ) (η : ℝ) (Γ : Subgroup (IntGL D.n)) (B T k : ℕ)
abbrev QuasiperiodicLift := Fin 2 → SquareMatrix D.n ℚ → Vec2 D.n ℝ → ℂ
def everyAtom (P : Fin 2 → SquareMatrix D.n ℚ → Vec2 D.n ℝ → Prop) : Prop := ∀ i l, HasCompatibleGaloisLift D B (t i) l → ∀ y ∈ IsTrivialOn D (realSquareMatrix l), P i l y
def ReducedPositionData (f : QuasiperiodicLift D) : Prop := everyAtom D t B (fun i l y => AsympMonotone D l (f i l) ∧ ∀ γ ∈ Γ,
  f i (queryKey γ * l * queryKey γ⁻¹) (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * f i l y) ∧
  ∀ l x, (∀ i, HasCompatibleGaloisLift D B (t i) (l i)) → nearTwistedFixedPoint D y₀ t η T l x → f 0 (l 0) x = f 1 (l 1) x
def normBoundedBy (f : QuasiperiodicLift D) (C : ℝ) : Prop := everyAtom D t B fun i l y => norm2 D k (f i l) y ≤ C
def IsNonvanishingForm2 (v : Vec2 D.n ℝ → ℂ) : Prop := coefficientSpace D Γ 1 k v ∧ ∃ y ∈ D.X, v y ≠ 0
def StructuralData (β : ℝ) (F : QuasiperiodicLift D) : Prop := (∀ l x, (∀ i, HasCompatibleGaloisLift D B (t i) (l i)) → nearTwistedFixedPoint D y₀ t η T l x → HasBoundedRepresentative β fun i => F i (l i) x) ∧
  ∀ i l, HasCompatibleGaloisLift D B (t i) l → ∃ (m : ℕ) (φ : Vec2 D.n ℝ → Fin m → ℂ), m ≤ β ∧ Span D (IsTrivialOn D (realSquareMatrix l)) (coefficientSpace D Γ l k) φ ∧
    ∀ y, reindexRat l y = y → SubFamily D T y → F i l y ≠ 0 ∧ (HasBoundedRepresentative β fun o : Option (Fin m) => o.elim (F i l y) (φ y)) ∧
      ∀ γ ∈ Γ, HasBoundedRepresentative β ![F i (queryKey γ * l * queryKey γ⁻¹) (act2 γ y), D.idx5 (domainActionMatrix D γ) y ^ k * F i l y]
end
def forAllCoordinateEmbeddings (P : ℕ → ∀ D : Datum2, ℕ → (Fin 2 → SquareMatrix D.n ℚ) → Subgroup (IntGL D.n) → ℕ → (ℕ → QuasiperiodicLift D → Prop) → Prop) : Prop :=
  ∀ η > 0, forAllGenerators fun c D X y₀ t => ∀ Γ Y B, GradingRep D Γ Y → P c D (X + Y) t Γ B (ReducedPositionData D y₀ t η Γ B (B ^ c))
def approxByModularForm : Prop := forAllCoordinateEmbeddings fun c D X t Γ B T => ∀ k Z f, c ≤ k → (X + k + Z + 2) ^ c ≤ B → T k f → normBoundedBy D t B k f 1 → ∃ u, coefficientSpace D Γ 1 k u ∧
  (∀ y ∈ D.X, norm2 D k u y ≤ c) ∧ everyAtom D t B fun i l y => IsReduced2 D Z y → norm2 D k (u - f i l) y ≤ 1 / 2
def approxByModularFormOfInputs : Prop := HasPairedFlagTransfer → QuadraticFieldExtensionBound → NumericalBounds → EmbeddingConjugacy → BoundedThetaSetupExists → pairReduction → fixedPointRationalApprox → UniformApproximationBound2 → approxByModularForm
def productApproxExpDecay : Prop := forAllCoordinateEmbeddings fun c D X t Γ B T => ∀ k k₀ (κ : ℕ) f u₀, c ≤ k₀ → (X + k + k₀ + κ + 2) ^ c ≤ B → T k f → normBoundedBy D t B k f 1 →
  coefficientSpace D Γ 1 k₀ u₀ → (∀ y ∈ D.X, norm2 D k₀ u₀ y ≤ 1) → ∃ v, coefficientSpace D Γ 1 (k₀ + k) v ∧
    normBoundedBy D t B (k₀ + k) (fun i l => u₀ * f i l - v) (Real.exp (-κ))
def productApproxOfApprox : Prop := approxByModularForm → boundedQuotientFamily → productApproxExpDecay
def pointNormComparison : Prop := forAllGenerators fun c D X _ t => ∀ B (Z k : ℕ) f, 0 < k → D.IsHolomorphicAtIdentity f → everyAtom D t B fun _ l x => (∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D k f y ≤ 1) →
  IsReduced2 D Z x → ∃ y ∈ IsTrivialOn D (realSquareMatrix l), IsReduced2 D ((X + 2) ^ c) y ∧ norm2 D k f x ≤ (X + Z + 2) ^ (c * k) * norm2 D k f y
def pointNormComparisonOfInputs : Prop := HasPairedFlagTransfer → EmbeddingConjugacy → IsGenericPair → pointNormComparison
def DuplicationModelHeightLowerBound : Prop := forAllGenerators fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, IsNonvanishingForm2 D (D.level2 3) k₀ u₀ ∧ (∀ y ∈ D.X, norm2 D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, GradingRep D Γ Y → HasCompatibleGaloisLift D B (t i) l → coefficientSpace D Γ l k f → (∃ C', ∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (norm2 D k f '' IsTrivialOn D (realSquareMatrix l)) C → ∃ y ∈ IsTrivialOn D (realSquareMatrix l),
      C ≤ (B + Y + k₀ + k + 2) ^ (c * (k₀ + k)) * norm2 D (k₀ + k) (u₀ * f) y)
def MainImplication5 : Prop := ModelDimensionFormula → NumericalBounds → RankStatement → SmallPointGapAndCounting → nearbyBoundedFixedPoint → boundedQuotientFamily → pointNormComparison → LocalApproximation → productValueTransferBound → DuplicationModelHeightLowerBound
def ZilberPink3 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (U V : Submodule ℂ E) (N : ℕ), Module.rank ℂ V ≤ N →
  (∀ u ∈ U, ∃ v ∈ V, (N + 2) * ‖u - v‖ ≤ ‖u‖) → Module.rank ℂ U ≤ N
def linearRelationOfSpan : Prop := forAllCoordinateEmbeddings fun c D X t Γ B T => ∀ k k₀ N (z : Vec2 D.n ℝ → Fin N → ℂ) (f : Fin (N + 1) → QuasiperiodicLift D), 0 < k → (X + 2) ^ c ≤ k₀ →
  (X + k + k₀ + 2) ^ c ≤ B → Span D D.X (coefficientSpace D Γ 1 (k₀ + k)) z → (∀ j, T k (f j) ∧ normBoundedBy D t B k (f j) 1) →
    ∃ a : Fin (N + 1) → ℂ, a ≠ 0 ∧ everyAtom D t B fun i l y => ∑ j, a j * f j i l y = 0
def linearRelationOfInputs : Prop := coordinateDependenceTransfer → productApproxExpDecay → DuplicationModelHeightLowerBound → ZilberPink3 → linearRelationOfSpan
def HolomorphicDivision2 : Prop := ∀ e (Ω : Set (Fin e → ℂ)) f g, IsOpen Ω → IsPreconnected Ω → DifferentiableOn ℂ f Ω → DifferentiableOn ℂ g Ω →
  (∃ x ∈ Ω, g x ≠ (0 : ℂ)) → (∀ x ∈ Ω, ∃ C : ℝ, ∀ᶠ y in nhds x, ‖f y‖ ≤ C * ‖g y‖) →
    ∃ q, DifferentiableOn ℂ q Ω ∧ ∀ x ∈ Ω, f x = q x * g x
def ModularApproximation : Prop := forAllCoordinateEmbeddings fun c D X t Γ B T => ∀ k f, (X + k + 2) ^ c ≤ B → T k f → ∃ u w v, coefficientSpace D Γ 1 k u ∧ w ≤ (X + k + 2) ^ c ∧
  IsNonvanishingForm2 D Γ w v ∧ everyAtom D t B fun i l y => v y ≠ 0 → u y = f i l y
def nonvanishingApproxOfInputs : Prop := BoundedThetaSetupExists → SmallPointGapAndCounting → nearbyBoundedFixedPoint → finiteCover → DenseGenericProjection → coordinateDependenceTransfer → boundedPointVanishingCriterion → DuplicationModelHeightLowerBound → linearRelationOfSpan → powerSumNonvanishing → HolomorphicDivision2 → ModularApproximation
def boundedProjectiveInversePolynomials : Prop := ∀ η > 0, forAllGenerators fun c D X y₀ t => ∀ Γ Y B k β F, GradingRep D Γ Y → (X + Y + k + 2) ^ c ≤ B → 0 ≤ β →
  StructuralData D y₀ t η Γ B (B ^ c) k β F → ∃ (r : ℕ) (z : Vec2 D.n ℝ → Fin r → ℂ) (w : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
    Span D D.X (coefficientSpace D Γ 1 k) z ∧ w ≤ (X + Y + k + 2) ^ c ∧ IsNonvanishingForm2 D Γ w v ∧ ∀ l y, HasCompatibleGaloisLift D B (t 0) l → reindexRat l y = y → SubFamily D B y → v y ≠ 0 →
      HasBoundedRepresentative ((B + β + 2) ^ c) fun o : Option (Fin r) => o.elim (F 0 l y) (z y)
def boundedBasisRepOfInputs : Prop := BoundedThetaSetupExists → SmallPointGapAndCounting → nearbyBoundedFixedPoint → boundedPointVanishingCriterion → ModularApproximation → siegelKernelSpanBound → boundedProjectiveInversePolynomials
def thetaChainOfInputs : Prop := Siegel2.ThetaBaseExistence → FrobeniusChoiceStatement → thetaHeightFromCommutingMatrices → PeriodMapProperties → CongruenceLiftOfLevel → BoundedPolynomialForIntegrality → DenseGenericProjection → coordinateDependenceTransfer → boundedPointVanishingCriterion → boundedProjectiveInversePolynomials → BoundedSeminormKernelGenerators → ThetaSpanInductionStep

structure AuxiliaryBounds (D : Datum2) (t : Fin 2 → SquareMatrix D.n ℚ) where
  H : Fin 2 → Datum2
  φ : ∀ i, Matrix (Fin D.n) (Fin (H i).n) ℚ
  c : Fin 2 → Vec2 D.n ℝ
  y : ∀ i, Vec2 (H i).n ℝ
  s : ∀ i, Fin 2 → SquareMatrix (H i).n ℚ
  ok : ∀ i, FixedLocusEmbedding D (t i) (H i) (φ i) (c i) ∧ CutOutInWeight2 (H i) (y i) (s i) ∧ ∀ j, ∃ H' φ' c', FixedLocusEmbedding (H i) (s i j) H' φ' c'
def boundedFieldConstruction : Prop := ∀ D₀ y₀ t₀, CoordStepRel D₀ y₀ t₀ → ∃ W : AuxiliaryBounds D₀ t₀, ∀ n, ∃ (c : ℕ) (q : ℚ) (η : ℝ), 0 < η ∧ ∀ D ι X t B, isIrreducibleDatum D → D.n ≤ n →
  AdmissibleExtension D₀ D ι X X → ExponentVector D ι t₀ t → ∃ g ≤ c, ∃ (α : Fin 2 → SquareMatrix D.n ℚ → SquareMatrix D.n ℚ)
    (r : Fin 2 → SquareMatrix D.n ℚ → Fin D.n → MatrixFamily g ℚ) (τ : Fin 2 → SquareMatrix D.n ℚ → Vec2 D.n ℝ → CoordinateFamily g),
    (∀ l T x, (∀ i, HasCompatibleGaloisLift D B (t i) (l i)) → nearTwistedFixedPoint D (reindexRat ι y₀) t η T l x →
      ∃ φ, IsBoundedIsogeny2 ((X + B + T + 2) ^ c) (τ 0 (l 0) x) (τ 1 (l 1) x) φ) ∧ ∀ i l, HasCompatibleGaloisLift D B (t i) l → neatCompatibleMonoid D B (α i l) ∧
      l * α i l = α i l * t i ∧ ApproximableFamily D l (r i l) (τ i l) ((X + B + 2) ^ c) q ∧ (∀ γ ∈ D.level2 3, ∀ T y, reindexRat l y = y → IsReduced2 D T y →
        ∃ φ, IsBoundedIsogeny2 ((X + B + T + 2) ^ c) (τ i l y) (τ i (queryKey γ * l * queryKey γ⁻¹) (act2 γ y)) φ) ∧ ∀ H φ ι' s B' j l',
        FixedLocusEmbedding D l H φ (reindexRat (α i l * ι) (W.c i)) → hasBoundedDenominator 1 φ → φ * ι' = α i l * ι * W.φ i → AdmissibleExtension (W.H i) H ι' B' B' → ExponentVector H ι' (W.s i) s →
        HasCompatibleGaloisLift H B' (s j) l' → ∃ d ≤ (X + B + B' + 2) ^ c,
          SeparatedByPoints D l (τ i l) D.level2 ((fun x => reindexRat φ x + reindexRat (α i l * ι) (W.c i)) '' IsTrivialOn H (realSquareMatrix l')) d
def thetaRatioHeightBound : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ n q p b c₁, ∃ c : ℕ, ∀ (D : Datum2) l l' r r' τ τ' B B₀ 𝒥 scale22 γ φ y, D.n ≤ n → isIrreducibleDatum D →
  |(killingMatrix2 D.L ℤ).det| ≤ (B : ℕ) → IsAdaptedFrame2 D.L D.y₀ D.y₀ B₀ → ApproximableFamily (g := g) D l r τ B q → ApproximableFamily D l' r' τ' B q → γ ∈ D.level2 3 → reindexRat l y = y →
  reindexRat l' (act2 γ y) = act2 γ y → SubFamily D B y → IsBoundedIsogeny2 B (τ y) (τ' (act2 γ y)) φ → 𝒥 y ≠ 0 → scale22 (act2 γ y) ≠ 0 → (∀ T ≥ (B + 2) ^ c₁,
    JointCoefficientBound D τ B₀ p b 𝒥 y T ((T + 2) ^ c₁) ∧ JointCoefficientBound D τ' B₀ p b scale22 (act2 γ y) T ((T + 2) ^ c₁)) →
  HasBoundedRepresentative ((B + 2) ^ c) (Sum.elim (totalVariationDistance D τ' M b scale22 (act2 γ y)) (D.idx5 (domainActionMatrix D γ) y ^ p • totalVariationDistance D τ M b 𝒥 y))
def thetaRatioBoundOfInputs : Prop := boundedBasisAndDisplacement → PeriodMapProperties → thetaHeightFromCommutingMatrices → LinearDescentOfTrivialTorsionFiber → thetaRatioHeightBound
def approximableRestriction : Prop := ∀ q' : ℚ, UniformInLevel fun c q D g l r τ B => ∀ l' (H : Datum2) φ z, IsTrivialOn D (realSquareMatrix l') ⊆ IsTrivialOn D (realSquareMatrix l) → D.EquivariantBasisChanges D l' → l' * l' = 1 →
  hasBoundedDenominator B l' → FixedLocusEmbedding D l' H φ z → hasBoundedDenominator 1 φ → φᵀ * killingMatrix2 D.L ℚ * φ = q' • killingMatrix2 H.L ℚ →
    ApproximableFamily (g := g) H 1 (fun k => ∑ i, φ i k • r i) (fun x => τ (reindexRat φ x + z)) ((B + 2) ^ c) (q * q')
def jacobianPowerRepresentation2 : Prop := ∀ n g, ∃ N > 0, ∀ (D : Datum2) l r τ B q (p b : ℕ) 𝒥 (C : ℝ), D.n ≤ n → isIrreducibleDatum D → ApproximableFamily (g := g) D l r τ B q → D.IsHolomorphicAtIdentity 𝒥 →
  (∃ H φ z, FixedLocusEmbedding D l H φ z) → 0 < C → (∀ y ∈ IsTrivialOn D (realSquareMatrix l), ‖𝒥 y‖ ^ 2 * blockMinGram D y ^ p = C * ((τ y).map im).det ^ b) → thetaChar D l τ (N * p) (N * b) (𝒥 ^ N)
def subdatumConstruction : Prop := ∀ D₀ t₀ H₀ φ₀ c₀, isIrreducibleDatum D₀ → D₀.EquivariantBasisChanges D₀ t₀ → t₀ * t₀ = 1 → FixedLocusEmbedding D₀ t₀ H₀ φ₀ c₀ → ∀ n, ∃ (c : ℕ) (q' : ℚ),
  ∀ D ι X t B α l, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X → ExponentVector D ι (fun _ => t₀) (fun _ => t) → neatCompatibleMonoid D B α → l * α = α * t → ∃ H φ ι',
    FixedLocusEmbedding D l H φ (reindexRat (α * ι) c₀) ∧ hasBoundedDenominator 1 φ ∧ φ * ι' = α * ι * φ₀ ∧ AdmissibleExtension H₀ H ι' ((X + B + 2) ^ c) ((X + B + 2) ^ c) ∧
    φᵀ * killingMatrix2 D.L ℚ * φ = q' • killingMatrix2 H.L ℚ ∧ D.EquivariantBasisChanges D l ∧ l * l = 1 ∧ hasBoundedDenominator ((X + B + 2) ^ c) l ∧
    (∀ Γ Y, GradingRep D Γ Y → ∃ Γ', GradingRep H Γ' ((X + Y + B + 2) ^ c) ∧ (∀ γ ∈ Γ, queryKey γ * l = l * queryKey γ → ∃ γ', queryKey γ * φ = φ * queryKey γ' ∧
      act2 γ (reindexRat (α * ι) c₀) = reindexRat (α * ι) c₀) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, queryKey γ * φ = φ * queryKey γ' ∧ queryKey γ * l = l * queryKey γ) ∧
    ∀ y ∈ H.X, ∀ T, (SubFamily H T y → SubFamily D ((X + B + T + 2) ^ c) (reindexRat φ y + reindexRat (α * ι) c₀)) ∧
      (SubFamily D T (reindexRat φ y + reindexRat (α * ι) c₀) → SubFamily H ((X + B + T + 2) ^ c) y)
def automorphyFactorPullback : Prop := ∀ n (q' : ℚ), ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ (D H : Datum2) l φ z, D.n ≤ n → isIrreducibleDatum D → D.EquivariantBasisChanges D l → l * l = 1 →
  FixedLocusEmbedding D l H φ z → φᵀ * killingMatrix2 D.L ℚ * φ = q' • killingMatrix2 H.L ℚ → (∀ f', H.IsHolomorphicAtIdentity f' ↔ ∃ f, D.IsHolomorphicAtIdentity f ∧ ∀ y ∈ H.X, f' y = f (reindexRat φ y + z)) ∧
    ∃ j ∈ H.polynomialGrowthFunctions, (fun y => (j y)⁻¹) ∈ H.polynomialGrowthFunctions ∧ ∀ y ∈ H.X, ‖j y‖ ^ 2 * blockMinGram H y ^ q = blockMinGram D (reindexRat φ y + z) ^ p ∧
      ∀ γ ∈ D.level2 3, ∀ γ', queryKey γ * φ = φ * queryKey γ' → queryKey γ * l = l * queryKey γ →
        j (act2 γ' y) * D.idx5 (domainActionMatrix D γ) (reindexRat φ y + z) ^ p = H.idx5 (domainActionMatrix H γ') y ^ q * j y
def subdatumBoundsOfInputs : Prop := HasPairedFlagTransfer → ModelDimensionFormula → QuadraticFieldExtensionBound → NumericalBounds → boundedBasisAndDisplacement → boundedIntegralKernelStatement → boundedUnitGenerators → SmallPointGapAndCounting → nearbyBoundedFixedPoint → BoundedThetaSetupExists → subdatumConstruction ∧ automorphyFactorPullback
def existsGradedFamily : Prop := ForAllLatticeBases CoordStepRel (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∀ M k B T, 0 < M → 3 ∣ M →
  ∃ F, StructuralData D y₀ t τ.2 (D.level2 M) B T (τ.1 * k) ((X + M + k + B + T + 2) ^ c) F
def gradedFamilyOfInputs : Prop := Siegel2.ThetaBaseExistence → FrobeniusChoiceStatement → BoundedThetaSetupExists → boundedFieldConstruction → jacobianIdentity → jacobianPowerRepresentation2 → BoxColumnHeightBound → thetaHeightFromCommutingMatrices → PeriodMapProperties → thetaRatioHeightBound → subdatumConstruction → automorphyFactorPullback → approximableRestriction → existsAdmissibleThetaChoice → ThetaSpanInductionStep → existsGradedFamily
def boundedHeightBasis : Prop := ForAllLatticeBases CoordStepRel (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : Vec2 D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.IsAutomorphicForm M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ IsNonvanishingForm2 D (D.level2 M) w' v ∧ ∀ l y, HasCompatibleGaloisLift D B (t 0) l → reindexRat l y = y → SubFamily D B y → v y ≠ 0 → z y ≠ 0 →
      HasBoundedRepresentative ((X + M + w + B + 2) ^ c) (z y)
def boundedHeightBasisOfInputs : Prop := existsGradedFamily → boundedProjectiveInversePolynomials → boundedHeightBasis
def nonvanishingAtTranslate : Prop := forAllGenerators fun c D X y₀ _ => ∀ Γ Y k v, GradingRep D Γ Y → IsNonvanishingForm2 D Γ k v → ∃ α, neatCompatibleMonoid D ((X + Y + k + 2) ^ c) α ∧ v (reindexRat α y₀) ≠ 0
def ExistsBoundedModularForm : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : Datum2) p (N : ℕ), D.n ≤ n → isIrreducibleDatum D → isIrreducibleDatum D' → AdmissibleExtension D' D p N N → |(killingMatrix2 D'.L ℤ).det| ≤ N →
  ∃ (q : ℕ) (j : Vec2 D'.n ℝ → ℂ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ D'.IsHolomorphicAtIdentity j ∧ (∀ y ∈ D'.X, j y ≠ 0) ∧ (∀ M w f, D.IsAutomorphicForm M w f →
    D'.IsAutomorphicForm (M * q) (D.n / D'.n * w) fun y => j y ^ w * f (reindexRat p y)) ∧ ∀ M w r (z : Vec2 D.n ℝ → Fin r → ℂ) Δ M' k f, CoordinateRankEmbedding D M w z Δ →
      0 < M' → D'.IsAutomorphicForm M' (D.n / D'.n * w * k) f → Int D'.X Set.univ k f fun y => j y ^ w • z (reindexRat p y)
def uniformFromCore : Prop := ∀ S, SubdataAndModularForms.boundedSectionSpan → boundedPointVanishingCriterion → boundedHeightBasis → thetaFrameFromSpanningSections S → RationalImageAndCanonicalHeightBound S → SubdataAndModularForms.boundedIntegralityClosure → existsGoodWronskianScalar → heightBound24 → crossIntegralityBound → uniformDimensionWitnessBound → SubdataAndModularForms.embeddingFactorizationBound → nonvanishingAtTranslate → ExistsBoundedModularForm → SubdataAndModularForms.ModelProjectiveEmbeddingBounds S

end PureShimura2.ModularFunctionBounds
