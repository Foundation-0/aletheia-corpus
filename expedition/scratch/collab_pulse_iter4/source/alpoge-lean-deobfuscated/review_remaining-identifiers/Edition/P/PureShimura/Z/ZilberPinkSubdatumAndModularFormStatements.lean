/- Reading edition
Defines sub-datum embeddings, cut-out pairs with Gaussian filtration data, and
modular-form spaces on rational fixed loci. States approximation, counting, vanishing,
dimension and transfer properties, and the implications that combine them.
-/

import P.PureShimura.A.AlgebraicBoundsInputHypotheses
import P.PureShimura.C.ChevalleyGroupStructureStatements
import P.PureShimura.E.EffectiveArithmeticInputStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex MvPolynomial
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix)

def hMem8 {a b : Type} (A : Matrix a b ℚ) : Matrix a b ℂ := A.map (Rat.cast : ℚ → ℂ)
def queryKey {n : ℕ} (γ : IntGL n) : SquareMatrix n ℚ := γ.1.map (Int.cast : ℤ → ℚ)
section
variable (D : Datum2)
def hPolar (y v : Vec2 D.n ℝ) : ℝ := v ⬝ᵥ D.twistedKillingForm y *ᵥ v
def HasNonscalarAdjointCommutant : Prop := ∃ ω ∈ boundedIntegralGeneratorData D, ∀ q : ℚ, ω ≠ q • 1
def hasBoundedFullSymmetricFrame : Prop := ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : Lie.RationalSlTwoFrame D.L J E A ⊤),
  Lie.IsSpecialPoint E ∧ P.IsGaloisCompatible2 ∧ Aᵀ = A ∧ 2 ≤ r
structure CutOutInWeight2 (y : Vec2 D.n ℝ) (t : Fin 2 → SquareMatrix D.n ℚ) : Prop where
  chartData2 : isIrreducibleDatum D ∧ HasNonscalarAdjointCommutant D ∧ hasBoundedFullSymmetricFrame D ∧ y ∈ D.X
  inv : ∀ i, D.EquivariantBasisChanges D (t i) ∧ t i * t i = 1 ∧ (∀ ω ∈ boundedIntegralGeneratorData D, ω * t i = t i * ω) ∧ reindexRat (t i) y = y
  tr : ∀ v ∈ D.pp y, (∀ i, reindexRat (t i) v = -v) → v = 0
  nd : ∀ i, ∃ P ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D), P ≠ 0 ∧ P * P = P ∧ ∀ W : Submodule ℝ (Vec2 D.n ℝ),
    (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, reindexRat (t i) v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥
structure FixedLocusEmbedding (t : SquareMatrix D.n ℚ) (H : Datum2) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : Vec2 D.n ℝ) : Prop where
  hom : isIrreducibleDatum H ∧ φ.rank = H.n ∧ ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ c *ᵥ countable_algebraicClosure_rat (φ *ᵥ x) = 0
  commutant_bound_of_pow_sub : (fun x => reindexRat φ x + c) '' H.X = IsTrivialOn D (realSquareMatrix t)
  lieCenter : (∀ ω ∈ boundedIntegralGeneratorData D, ∃ ω' ∈ boundedIntegralGeneratorData H, ω * φ = φ * ω') ∧ ∀ ω' ∈ boundedIntegralGeneratorData H, ∃ ω ∈ boundedIntegralGeneratorData D, ω * φ = φ * ω'
  killingMatrix2 : ∃ q : ℚ, 0 < q ∧ φᵀ * killingMatrix2 D.L ℚ * φ = q • killingMatrix2 H.L ℚ
variable {D} {m k : ℕ} (ρ : Fin D.n → SquareMatrix m ℚ) (ψ a : SquareMatrix m ℚ)
def complexRho (x : Vec2 D.n ℂ) : SquareMatrix m ℂ := ∑ i, x i • hMem8 (ρ i)
def Intertwining2 (φ : Matrix (Fin D.n) (Fin k) ℚ) : Set (SquareMatrix m ℂ) :=
  {c | c * hMem8 a = hMem8 a * c ∧ ∀ x, c * complexRho ρ (hMem8 φ *ᵥ x) = complexRho ρ (hMem8 φ *ᵥ x) * c}
structure DualityCondition (y : Vec2 D.n ℝ) (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : SquareMatrix m ℚ) : Prop where
  main_of_bounds : e * e = e ∧ eᵀ * ψ = ψ * e ∧ hMem8 e ∈ Intertwining2 ρ a φ ∧ ∀ x, complexRho ρ (hMem8 φ *ᵥ x) * hMem8 e = 0 → x = 0
  iso : ∀ c ∈ Intertwining2 ρ a φ, hMem8 e * c * hMem8 e * complexRho ρ (permutationTags y) = complexRho ρ (permutationTags y) * (hMem8 e * c * hMem8 e)
  ext : ∃ Ψ : SquareMatrix m (MvPolynomial (Fin m × Fin m) ℚ), ∀ g G : SquareMatrix m ℂ, G = Ψ.map (aeval fun i => g i.1 i.2) →
    gᵀ * hMem8 ψ * g = hMem8 ψ → g * (1 - hMem8 e) = 1 - hMem8 e → (∀ c ∈ Intertwining2 ρ a φ, hMem8 e * c * hMem8 e * g = g * (hMem8 e * c * hMem8 e)) →
    (∀ p ∈ Algebra.adjoin ℂ {hMem8 a}, p * p = p → (1 - p + p * g).det = 1) →
    (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → (g = 1 → G = 1) ∧ G * hMem8 e = g * hMem8 e ∧
      Gᵀ * hMem8 ψ * G = hMem8 ψ ∧ (∀ c ∈ Intertwining2 ρ a φ, c * G = G * c) ∧ (∀ x, ∃ x', G * complexRho ρ x = complexRho ρ x' * G) ∧
      ∀ x, ∃ x', G * complexRho ρ (hMem8 φ *ᵥ x) = complexRho ρ (hMem8 φ *ᵥ x') * G
structure GaussianFiltrationData (y : Vec2 D.n ℝ) (z : SquareMatrix m ℝ) (t : Fin 2 → SquareMatrix D.n ℚ) (e : Fin 2 → SquareMatrix m ℚ) : Prop where
  cut : CutOutInWeight2 D y t
  pair : Pair D m ρ ψ a z t e ∧ a ≠ 0
  hCommutant2 : ∀ c : SquareMatrix m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}
  lieCenter : ∀ i (c : SquareMatrix m ℚ), c * a = a * c → (∀ x, t i *ᵥ x = x → c * ∑ k, x k • ρ k = (∑ k, x k • ρ k) * c) → c * e i = e i * c
  gen : ∃ p ∈ Algebra.adjoin ℝ {realSquareMatrix a}, p ≠ 0 ∧ p * p = p ∧ ∀ (h : Fin 2 → SquareMatrix D.n ℝ) (A : Fin 2 → SquareMatrix m ℝ),
    (∀ i, h i ∈ FrameworkConditions D ∧ h i * realSquareMatrix (t i) = realSquareMatrix (t i) * h i ∧ IsUnit (A i) ∧ A i * realSquareMatrix a = realSquareMatrix a * A i ∧
      ∀ j, A i * realSquareMatrix (ρ j) = (∑ l, h i l j • realSquareMatrix (ρ l)) * A i) →
    (realSquareMatrix (e 0) * p).rank ≤ (realSquareMatrix (e 1) * (A 1)⁻¹ * A 0 * realSquareMatrix (e 0) * p).rank + 2
  sub : ∀ i, ∃ H φ c y' t', FixedLocusEmbedding D (t i) H φ c ∧ CutOutInWeight2 H y' t' ∧ ∀ j, ∃ H' φ' c' e', FixedLocusEmbedding H (t' j) H' φ' c' ∧ e' * e i = e' ∧
    (∀ b ∈ Intertwining2 ρ a φ, b * hMem8 e' = hMem8 e' * b) ∧ DualityCondition ρ ψ a (reindexRat φ y' + c) (φ * φ') e'
end
def CoordStepRel (D : Datum2) (y : Vec2 D.n ℝ) (t : Fin 2 → SquareMatrix D.n ℚ) : Prop := ∃ m ρ ψ a z e, GaussianFiltrationData (m := m) ρ ψ a y z t e
def hasBoundedRepresentationData (D : Datum2) : Prop := ∃ y t, CoordStepRel D y t
def positiveRepresentationTraceBounds : Prop := ∀ D, isIrreducibleDatum D → HasNonscalarAdjointCommutant D → hasBoundedFullSymmetricFrame D → hasBoundedRepresentationData D

section
variable (D : Datum2)
def GradingRep (Γ : Subgroup (IntGL D.n)) (Y : ℕ) : Prop := Γ ≤ D.level2 3 ∧ 0 < Γ.relIndex (D.level2 3) ∧ Γ.relIndex (D.level2 3) ≤ Y
def AsympMonotone (l : SquareMatrix D.n ℚ) (f : Vec2 D.n ℝ → ℂ) : Prop := D.IsHolomorphicAtIdentity f ∧ ∃ (C : ℝ) (j : ℕ), ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ‖f y‖ ≤ C * (1 + ‖y‖) ^ j
def coefficientSpace (Γ : Subgroup (IntGL D.n)) (l : SquareMatrix D.n ℚ) (k : ℕ) (f : Vec2 D.n ℝ → ℂ) : Prop := AsympMonotone D l f ∧
  ∀ γ ∈ Γ, queryKey γ * l = l * queryKey γ → ∀ y ∈ IsTrivialOn D (realSquareMatrix l), f (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * f y
def neatCompatibleMonoid (B : ℕ) (α : SquareMatrix D.n ℚ) : Prop := D.EquivariantBasisChanges D α ∧ realSquareMatrix α ∈ FrameworkConditions D ∧ hasBoundedDenominator B α
def HasCompatibleGaloisLift (B : ℕ) (t l : SquareMatrix D.n ℚ) : Prop := ∃ α, neatCompatibleMonoid D B α ∧ l * α = α * t
def nearTwistedFixedPoint (y : Vec2 D.n ℝ) (t : Fin 2 → SquareMatrix D.n ℚ) (η : ℝ) (B : ℕ) (l : Fin 2 → SquareMatrix D.n ℚ) (x : Vec2 D.n ℝ) : Prop := SubFamily D B x ∧
  (∀ i, reindexRat (l i) x = x) ∧ ∃ h ∈ FrameworkConditions D, ∀ i v, hPolar D (h *ᵥ y) ((realSquareMatrix (l i) * h - h * realSquareMatrix (t i)) *ᵥ v) ≤ η * hPolar D y v
def Span {r : ℕ} (A : Set (Vec2 D.n ℝ)) (P : (Vec2 D.n ℝ → ℂ) → Prop) (z : Vec2 D.n ℝ → Fin r → ℂ) : Prop :=
  (∀ i, P (z · i)) ∧ ∀ f, P f → ∃ b, ∀ y ∈ A, f y = b ⬝ᵥ z y
end
def ForAllLatticeBases (R : ∀ D : Datum2, Vec2 D.n ℝ → (Fin 2 → SquareMatrix D.n ℚ) → Prop) {T : Type} (Q : T → Prop)
    (P : ℕ → T → ∀ D : Datum2, ℕ → Vec2 D.n ℝ → (Fin 2 → SquareMatrix D.n ℚ) → Prop) : Prop := ∀ D₀ y₀ t₀, R D₀ y₀ t₀ → ∀ n, ∃ c τ, Q τ ∧
  ∀ D ι X t, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X → ExponentVector D ι t₀ t → P c τ D X (reindexRat ι y₀) t
abbrev forAllGenerators (P : ℕ → ∀ D : Datum2, ℕ → Vec2 D.n ℝ → (Fin 2 → SquareMatrix D.n ℚ) → Prop) : Prop :=
  ForAllLatticeBases CutOutInWeight2 (fun _ : Unit => True) fun c _ => P c
def forAllPeriodPoints (P : ℕ → Datum2 → ℕ → Prop) : Prop := ∀ n, ∃ c : ℕ, ∀ (D : Datum2) (X : ℕ), D.n ≤ n → isIrreducibleDatum D → |(killingMatrix2 D.L ℤ).det| ≤ X → P c D X

def BoundedThetaSetupExists : Prop := ∀ (D : Datum2) (α : SquareMatrix D.n ℚ) (q : ℕ), isIrreducibleDatum D → hasBoundedFullSymmetricFrame D ∨ (∃ D₀ ι X, isIrreducibleDatum D₀ ∧ hasBoundedFullSymmetricFrame D₀ ∧ AdmissibleExtension D₀ D ι X X) →
  D.EquivariantBasisChanges D α → q.Coprime 3 → (∀ i j, ((α - 1) i j / 3).den ∣ q) → realSquareMatrix α ∈ FrameworkConditions D
def ApproxStatement : Prop := forAllGenerators fun c D X y₀ _ => ∀ Z y, IsReduced2 D Z y → ∃ α, neatCompatibleMonoid D ((X + Z + 2) ^ c) α ∧ approxClosure D 1 (reindexRat α y₀) y
def pairReduction : Prop := forAllGenerators fun c D X y₀ _ => ∀ Z, ∀ h ∈ FrameworkConditions D, IsReduced2 D Z (h *ᵥ y₀) → ∃ α, neatCompatibleMonoid D ((X + Z + 2) ^ c) α ∧
  ∀ v, Z * hPolar D (h *ᵥ y₀) ((realSquareMatrix α - h) *ᵥ v) ≤ hPolar D y₀ v
def fixedPointRationalApprox : Prop := forAllPeriodPoints fun c D X => ∀ (B : ℕ) (l : Fin 2 → SquareMatrix D.n ℚ) x, 0 < B → (∀ i, D.EquivariantBasisChanges D (l i) ∧ hasBoundedDenominator B (l i) ∧
  reindexRat (l i) x = x) → IsReduced2 D B x → ∃ x', SubFamily D ((X + B + 2) ^ c) x' ∧ approxClosure D (1 / B) x' x ∧ ∀ i, reindexRat (l i) x' = x'
def SmallPointGapAndCounting : Prop := forAllPeriodPoints fun c D X => ∀ Γ Y B, GradingRep D Γ Y → ∃ s : Finset (SquareMatrix D.n ℚ × Vec2 D.n ℝ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ l x, D.EquivariantBasisChanges D l → hasBoundedDenominator B l → reindexRat l x = x → IsReduced2 D B x → ∃ γ ∈ Γ, ∃ p ∈ s, p.1 * queryKey γ = queryKey γ * l ∧ reindexRat p.1 p.2 = p.2 ∧
    approxClosure D (1 / B) p.2 (act2 γ x)
def UniformFiltrationExistence : Prop := ∀ n, ∃ c₀ : ℕ, ∀ C : ℕ, forAllPeriodPoints fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯, X + 2 ≤ T ∧
  T ≤ (X + 2) ^ c ∧ ∃ y₁, IsReduced2 D T y₁ ∧ ∃ (s : ℕ) (τ : Fin s → ℝ) (κ : Fin s → Vec2 D.n ℝ) (h : Vec2 D.n ℝ),
    Lie.OrthogonalTripotentDecomposition D.L y₁ h τ κ ∧ y = NormedSpace.exp (ad D.L ℝ h) *ᵥ y₁ ∧ (∀ j, C * Real.log T ≤ τ j) ∧
    (∀ t, EntrywiseAnalyticAt.hasFamilySizeWithAdvice D (realSquareMatrix t) → hasBoundedDenominator T t → reindexRat t y = y → reindexRat t h = h) ∧ ∀ μ : ℝ, ∃ S : Set (Vec2 D.n ℤ),
      (∀ v ∈ S, hPolar D y₁ (countable_algebraicClosure_rat (matrixCentralizer v)) ≤ T) ∧ ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν =
        Submodule.span ℝ ((fun v => countable_algebraicClosure_rat (matrixCentralizer v)) '' S)
def boundedQuotientFamily : Prop := forAllPeriodPoints fun c D X => ∀ Γ Y l (B k κ : ℕ) f, GradingRep D Γ Y → D.EquivariantBasisChanges D l → l * l = 1 → hasBoundedDenominator B l → 0 < k → coefficientSpace D Γ l k f →
  (∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D k f y ≤ 1) → ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ¬ IsReduced2 D ((X + Y + B + k + κ + 2) ^ c) y → norm2 D k f y ≤ Real.exp (-κ)
def LocalApproximation : Prop := forAllPeriodPoints fun c D X => ∀ (Z k : ℕ) y (b : ℂ) (ℓ : Vec2 D.n ℂ →L[ℂ] ℂ), IsReduced2 D Z y → (X + Z + 2) ^ c ≤ k → ‖b‖ ≤ 1 →
  (∀ v, ‖ℓ v‖ ^ 2 ≤ ‖star v ⬝ᵥ (D.twistedKillingForm y).map ofReal *ᵥ v‖) → ∃ f, D.IsAutomorphicForm 3 k f ∧ (∀ x ∈ D.X, norm2 D k f x ≤ c) ∧
    ∀ x, approxClosure D (1 / k) x y → ‖f x * D.idx5 (EntrywiseAnalyticAt.tensor2 D y) x ^ k / √(EntrywiseAnalyticAt.blockMinGram D y ^ k) - b - ℓ (D.co y x)‖ ≤ 1 / k ^ 3
def finiteCover : Prop := forAllPeriodPoints fun c D X => ∀ M, 0 < M → 3 ∣ M → ∃ w r, 0 < w ∧ w ≤ (X + M + 2) ^ c ∧ ∃ z : Vec2 D.n ℝ → Fin r → ℂ,
  (∀ i, D.IsAutomorphicForm M w (z · i)) ∧ ∀ k f, D.IsAutomorphicForm M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
def DerivationFromBoundedRelations : Prop := forAllPeriodPoints fun c D _ => ∀ M w (s : Vec2 D.n ℝ → Fin (domainComplexDimension D + 1) → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.IsAutomorphicForm M w (s · i)) →
  (∀ k f, D.IsAutomorphicForm M (w * k) f → Int D.X Set.univ k f s) → ∀ k, c * w ≤ k → ∀ y ∈ D.X, ∀ g, D.IsHolomorphicAtIdentity g → ∃ f, D.IsAutomorphicForm M k f ∧ Control D k f ∧
    f y = g y ∧ (∀ v, D.pm D.y₀ *ᵥ v = v → directionalDeriv D v f y = directionalDeriv D v g y) ∧
    ∀ x ∈ D.X, Siegel2.NonzeroScalarProportional (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.level2 M, x = act2 γ y
def holomorphicQuotientIsModular : Prop := ∀ D Γ Y k k' f g φ, isIrreducibleDatum D → HasNonscalarAdjointCommutant D → GradingRep D Γ Y → coefficientSpace D Γ 1 (k + k') f → coefficientSpace D Γ 1 k' g → (∃ y ∈ D.X, g y ≠ 0) →
  D.IsHolomorphicAtIdentity φ → (∀ y ∈ D.X, f y = φ y * g y) → coefficientSpace D Γ 1 k φ
def coordinateDependenceTransfer : Prop := ∀ D₀, isIrreducibleDatum D₀ → ∀ n, ∃ c : ℕ, ∀ D ι X Γ Y k j (f : Fin j → Vec2 D.n ℝ → ℂ), isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X →
  GradingRep D Γ Y → (∀ i, coefficientSpace D Γ 1 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ (X + 2) ^ c * Y * (k + 1) ^ domainComplexDimension D
def boundedSectionSpan : Prop := ∀ w₀, 0 < w₀ → forAllGenerators fun c D X _ _ => ∀ M, 0 < M → 3 ∣ M → ∃ w, w₀ ∣ w ∧ ∀ r (z : Vec2 D.n ℝ → Fin r → ℂ),
  LinearIndependent ℂ (fun i (y : D.X) => z y i) → Span D D.X (D.IsAutomorphicForm M w) z → CoordinateRankEmbedding D M w z ((X + M + 2) ^ c)
def productValueTransferBound : Prop := ∀ e, ∃ c : ℕ, ∀ (f g : (Fin e → ℂ) → ℂ) (p q : Fin e → ℂ), DifferentiableOn ℂ f (Metric.ball 0 5) →
  DifferentiableOn ℂ g (Metric.ball 0 5) → (∀ x ∈ Metric.ball 0 5, ‖f x‖ ≤ 1 ∧ ‖g x‖ ≤ 1) → ‖p‖ ≤ 1 → ‖q‖ ≤ 1 →
    ∃ x, ‖x‖ ≤ 1 ∧ ‖f p * g q‖ ^ c ≤ ‖f x * g x‖
def powerSumNonvanishing : Prop := ∀ e > 0, ∃ c : ℕ, ∀ (L : Type) [Field L] (j : MvPolynomial (Fin (e + 1)) ℂ →+* L) (u ψ : L) (δ k₀ ρ m K : ℕ)
  (I : Submodule ℂ (MvPolynomial (Fin (e + 1)) ℂ)), Function.Injective j → u ≠ 0 → E.LaurentPoly j k₀ u → (∀ x : Fin (δ + 1) → L,
    ∃ b : Fin (δ + 1) → MvPolynomial (Fin (e + 1)) ℂ, b ≠ 0 ∧ ∑ i, j (b i) * x i = 0) → I ≤ homogeneousSubmodule _ ℂ K →
  (K + e).choose e * K ≤ Module.finrank ℂ I * K + ρ * K ^ e → (δ + k₀ + ρ + 2) ^ c ≤ m → m ≤ K →
  (∀ P ∈ I, j.IsIntegralElem (j P * u * ψ ^ m)) → j.IsIntegralElem ψ
def boundedPointVanishingCriterion : Prop := forAllGenerators fun c D X _ t => ∀ Γ Y k B f, GradingRep D Γ Y → (X + Y + k + 2) ^ c ≤ B → coefficientSpace D Γ 1 k f →
  (∀ l y, HasCompatibleGaloisLift D B (t 0) l → reindexRat l y = y → SubFamily D B y → f y = 0) → ∀ y ∈ D.X, f y = 0
def vanishingAtSmallPointsCriterion : Prop := forAllPeriodPoints fun c D X => ∀ Γ Y k f, GradingRep D Γ Y → coefficientSpace D Γ 1 k f → (∀ y, SubFamily D ((X + Y + k + 2) ^ c) y → f y = 0) →
  ∀ y ∈ D.X, f y = 0
def ModularApproximation : Prop := ∀ η > 0, forAllGenerators fun c D X y₀ t => ∀ Γ Y k B (f : Fin 2 → SquareMatrix D.n ℚ → Vec2 D.n ℝ → ℂ), GradingRep D Γ Y →
  (X + Y + k + 2) ^ c ≤ B → (∀ i l, HasCompatibleGaloisLift D B (t i) l → AsympMonotone D l (f i l) ∧ ∀ γ ∈ Γ, ∀ y ∈ IsTrivialOn D (realSquareMatrix l),
    f i (queryKey γ * l * queryKey γ⁻¹) (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * f i l y) →
  (∀ l x, (∀ i, HasCompatibleGaloisLift D B (t i) (l i)) → nearTwistedFixedPoint D y₀ t η (B ^ c) l x → f 0 (l 0) x = f 1 (l 1) x) →
    ∃ u, coefficientSpace D Γ 1 k u ∧ ∀ i l, HasCompatibleGaloisLift D B (t i) l → Set.EqOn u (f i l) (IsTrivialOn D (realSquareMatrix l))
def boundedCoordinateWitness : Prop := ∀ g, Siegel2.EventuallyOnPositiveMultiples fun M => ∃ c : ℕ, ∀ τ ∈ Siegel2.siegelProof g, ∀ (B : ℝ) (N : ℕ), 0 ≤ B → 0 < N → HasBoundedRepresentative B (Siegel2.thetaConstantAtLevel M τ) →
  HasBoundedRepresentative ((B + N + 2) ^ c) (Siegel2.thetaConstantAtLevel (M * N) τ) ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
    HasBoundedRepresentative ((B + N + 2) ^ c) (Sum.elim (fun i => Siegel2.thetaConstantAtLevel M (Siegel2.rationalSymplecticAction α τ) i ^ 2)
      fun i => ((hMem8 α).toBlocks₂₁ * τ + (hMem8 α).toBlocks₂₂).det * Siegel2.thetaConstantAtLevel M τ i ^ 2)
def thetaHeightFromCommutingMatrices : Prop := ∀ g, Siegel2.EventuallyOnPositiveMultiples fun M => ∃ c : ℕ, ∀ τ ∈ Siegel2.siegelProof g, ∀ (N : ℕ) (U : Set (Siegel2.MatrixFamily g ℤ)),
  (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧ Siegel2.hcLe2 τ * A.map Int.cast = A.map Int.cast * Siegel2.hcLe2 τ ∧
    -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ N) →
  Siegel2.hcLe2 τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U) → HasBoundedRepresentative ((N + 2) ^ c) (Siegel2.thetaConstantAtLevel M τ)
def polynomialMatrixSquareRoot : Prop := ∀ m, ∃ c r : ℕ, 0 < r ∧ ∀ (β : SquareMatrix m ℤ) (N : ℕ), (∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x.im = 0 ∧
  0 < x.re ∧ x.re ≤ N) → ∃ (T : SquareMatrix r (Polynomial ℤ)) (q : ℕ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ Tᵀ = T ∧
    (∀ i j, (T i j).natDegree ≤ c ∧ ∀ s, |(T i j).coeff s| ≤ (N + 2) ^ c) ∧
    (T * T).map (Polynomial.aeval β) = diagonal fun _ => q ^ 2 • β
def boundedSubdatumTransfer : Prop := ∀ D₀ t₀ H₀ φ₀ c₀, isIrreducibleDatum D₀ → hasBoundedFullSymmetricFrame D₀ → D₀.EquivariantBasisChanges D₀ t₀ → t₀ * t₀ = 1 →
  FixedLocusEmbedding D₀ t₀ H₀ φ₀ c₀ → ∀ n, ∃ c p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ D ι X t Γ Y B α l, isIrreducibleDatum D →
  D.n ≤ n → AdmissibleExtension D₀ D ι X X → ExponentVector D ι (fun _ => t₀) (fun _ => t) → GradingRep D Γ Y → neatCompatibleMonoid D B α → l * α = α * t → ∃ H φ ι' Γ', ∃ j : Vec2 H.n ℝ → ℂ,
    FixedLocusEmbedding D l H φ (reindexRat (α * ι) c₀) ∧ hasBoundedDenominator 1 φ ∧ φ * ι' = α * ι * φ₀ ∧ AdmissibleExtension H₀ H ι' ((X + B + 2) ^ c) ((X + B + 2) ^ c) ∧
    GradingRep H Γ' ((X + Y + B + 2) ^ c) ∧ (∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, queryKey γ * φ = φ * queryKey γ' ∧ queryKey γ * l = l * queryKey γ) ∧
    (∀ y ∈ H.X, j y ≠ 0 ∧ ∀ B', (SubFamily H B' y → SubFamily D ((X + B + B' + 2) ^ c) (reindexRat φ y + reindexRat (α * ι) c₀)) ∧
      (SubFamily D B' (reindexRat φ y + reindexRat (α * ι) c₀) → SubFamily H ((X + B + B' + 2) ^ c) y)) ∧ ∀ k f', coefficientSpace H Γ' 1 (q * k) f' ↔
        H.IsHolomorphicAtIdentity f' ∧ ∃ f, coefficientSpace D Γ l (p * k) f ∧ ∀ y ∈ H.X, f' y = j y ^ k * f (reindexRat φ y + reindexRat (α * ι) c₀)
def existsGradedFamily : Prop := ForAllLatticeBases CoordStepRel (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∃ fr : Fin 2 → SquareMatrix D.n ℚ → Vec2 D.n ℝ → ℂ,
  (∀ B l x, (∀ i, HasCompatibleGaloisLift D B (t i) (l i)) → nearTwistedFixedPoint D y₀ t τ.2 B l x → HasBoundedRepresentative ((X + B + 2) ^ c) fun i => fr i (l i) x) ∧
  ∀ i B l, HasCompatibleGaloisLift D B (t i) l → (∀ y, reindexRat l y = y → SubFamily D B y → fr i l y ≠ 0 ∧ ∀ γ ∈ D.level2 3, HasBoundedRepresentative ((X + B + 2) ^ c)
      ![fr i (queryKey γ * l * queryKey γ⁻¹) (act2 γ y), D.idx5 (domainActionMatrix D γ) y ^ τ.1 * fr i l y]) ∧
    ∀ M k, 0 < M → 3 ∣ M → ∃ r ≤ (X + B + M + k + 2) ^ c, ∃ φ : Vec2 D.n ℝ → Fin r → ℂ,
      Span D (IsTrivialOn D (realSquareMatrix l)) (coefficientSpace D (D.level2 M) l (τ.1 * k)) φ ∧ ∀ B', ∀ y, reindexRat l y = y → SubFamily D B' y →
        HasBoundedRepresentative ((X + B + B' + M + k + 2) ^ c) fun o : Option (Fin r) => o.elim (fr i l y ^ k) (φ y)
def boundedHeightBasis : Prop := ForAllLatticeBases CoordStepRel (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : Vec2 D.n ℝ → Fin r → ℂ), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.IsAutomorphicForm M w) z ∧
    ∀ l y, HasCompatibleGaloisLift D B (t 0) l → reindexRat l y = y → SubFamily D B y → z y ≠ 0 → HasBoundedRepresentative ((X + M + w + B + 2) ^ c) (z y)
def thetaFrameFromSpanningSections (S : Scheme2) : Prop := ∀ (D : Datum2) M w r (z : Vec2 D.n ℝ → Fin r → ℂ) Δ A B, HasNonscalarAdjointCommutant D → CoordinateRankEmbedding D M w z Δ →
  Span D D.X (D.IsAutomorphicForm M w) z → HolomorphicGrowth D M (2 * w) A → (∀ y ∈ A, D.sd y = 0 ∧ HasBoundedRepresentative B (z y)) → scaledOrbitSet D M w ((S.C D).θ M) z
def boundedIntegralityClosure : Prop := ∀ (A κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (B B' : ℝ) (k k' : ℕ) a (b : A → κ → ℂ)
  (c : A → κ' → ℂ), 0 < k' → IntegralBoundedRelation X B k a b → ((∀ i, IntegralBoundedRelation X B' k' (b · i) c) → IntegralBoundedRelation X (B + k * B') (k * k') a c) ∧
    IntegralBoundedRelation X (k' * B) k (fun y => a y ^ k') (fun y i => b y i ^ k') ∧ IntegralBoundedRelation X (k' * B) (k * k') (fun y => a y ^ k') b ∧
    (∀ d, IsBoundedAlgebraic B' d → IntegralBoundedRelation X (B + B') k (fun y => d * a y) b) ∧
    ∀ ρ : A → ℂ, IntegralBoundedRelation X B k (fun y => ρ y ^ k * a y) fun y => ρ y • b y
def heightSubmodule : Prop := ∀ (A K L : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [CharZero K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]
  (π : A) (σ : Type) [DecidableEq σ] (m : ℕ) (T : (σ →₀ ℕ) → L →+ L), Irreducible π → T 0 = AddMonoidHom.id L →
  (∀ ν, ν.degree ≤ m → (∀ f g, T ν (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal ν, T p.1 f * T p.2 g) ∧
    ∀ a, IsIntegral A (T ν (algebraMap A L a))) → ∀ f ν, ν.degree ≤ m → IsIntegral A f →
    IsIntegral A ((Module.finrank K L * algebraMap A L π) ^ (2 * ν.degree - 1) * T ν f)
def embeddingFactorizationBound : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : Datum2) (X : ℕ), D.n ≤ n → isIrreducibleDatum D → isIrreducibleDatum D' → |(killingMatrix2 D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : Datum2, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, AdmissibleExtension D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.EquivariantBasisChanges D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, isIrreducibleDatum p.1 ∧ p.1.n = D.n ∧ AdmissibleExtension D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, ExponentVector p.1 p.2 t' t → HasCompatibleGaloisLift D' B (t' 0) l' →
      reindexRat l' y = y → SubFamily D' B y → ∃ l, HasCompatibleGaloisLift p.1 ((X + B + 2) ^ c) (t 0) l ∧ reindexRat l (reindexRat p.2 y) = reindexRat p.2 y ∧
        SubFamily p.1 ((X + B + 2) ^ c) (reindexRat p.2 y)) ∧ ∃ j, D'.IsHolomorphicAtIdentity j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, CoordinateRankEmbedding p.1 M w z Δ →
        (∀ i, D'.IsAutomorphicForm M (e * w) fun y => j y ^ w * z (reindexRat p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.IsAutomorphicForm M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (reindexRat p.2 y)
def ModelProjectiveEmbeddingBounds (S : Scheme2) : Prop := ∀ D₀, hasBoundedRepresentationData D₀ → ∀ n, ∃ (c : ℕ) (r : Datum2 → ℕ → ℕ)
  (z : ∀ D M, Vec2 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, CoordinateRankEmbedding D M w (z D M) ((X + 2) ^ c) ∧ scaledOrbitSet D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, GaussianRayAgreement D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', isIrreducibleDatum D' → AdmissibleExtension D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic ((X + Real.log N + 2) ^ c) d ∧ ∀ α, AdmissibleExtension D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.IsHolomorphicAtIdentity j ∧ ExplicitAbc D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (reindexRat α y)) (z D' M')
def ThetaSetupFromQuantitativeBounds : Prop := FiniteGrowthAlgebra.ExistsStdRootGrading → FiniteGrowthAlgebra.BoundedSeminormKernelGenerators → FiniteGrowthAlgebra.boundedCommonFieldExtension → FiniteGrowthAlgebra.domainAutomorphismProperties → FiniteGrowthAlgebra.InvariantsSeparateCartanOrbits → FiniteGrowthAlgebra.IntegralSemisimpleConjugacy → BoundedThetaSetupExists
def rationalApproxAssembly : Prop := E.BoundedFrobeniusPrime → FiniteGrowthAlgebra.ExistsStdRootGrading → FiniteGrowthAlgebra.BoundedSeminormKernelGenerators → FiniteGrowthAlgebra.FrobeniusProjectiveFiltration → FiniteGrowthAlgebra.PadicQuadraticAdjointApproximation → FiniteGrowthAlgebra.CongruenceApproxOfExp → BoundedThetaSetupExists → SmallPointGapAndCounting → ApproxStatement
def ReductionStatement : Prop := E.BoundedFrobeniusPrime → FiniteGrowthAlgebra.ExistsStdRootGrading → FiniteGrowthAlgebra.CongruenceApproxOfExp → BoundedThetaSetupExists → ApproxStatement → pairReduction
def quotientDecayFromCone : Prop := UniformFiltrationExistence → boundedQuotientFamily
def dominatingFormsAssembly : Prop := UniformFiltrationExistence → SmallPointGapAndCounting → finiteCover
def holomorphicQuotientFromJordan : Prop := FiniteGrowthAlgebra.JordanSl2Decomposition → holomorphicQuotientIsModular
def formDimensionBoundAssembly : Prop := UniformFiltrationExistence → finiteCover → DerivationFromBoundedRelations → boundedQuotientFamily → IsGenericPair → LocalApproximation → SmallPointGapAndCounting → E.GlobalSections2 → coordinateDependenceTransfer
def sectionSpanAssembly : Prop := UniformFiltrationExistence → finiteCover → DerivationFromBoundedRelations → holomorphicQuotientIsModular → coordinateDependenceTransfer → boundedSectionSpan
def vanishingCriteriaAssembly : Prop := UniformFiltrationExistence → fixedPointRationalApprox → SmallPointGapAndCounting → boundedQuotientFamily → LipschitzNormBound → LocalApproximation → vanishingAtSmallPointsCriterion ∧ (pairReduction → boundedPointVanishingCriterion)
def nonvanishingApproxOfInputs : Prop := BoundedThetaSetupExists → pairReduction → fixedPointRationalApprox → SmallPointGapAndCounting → UniformApproximationBound2 → LipschitzNormBound → UniformFiltrationExistence → boundedQuotientFamily → IsGenericPair → LocalApproximation → coordinateDependenceTransfer → boundedSectionSpan → productValueTransferBound → powerSumNonvanishing → ModularApproximation
def subdatumTransferAssembly : Prop := BoundedThetaSetupExists → SmallPointGapAndCounting → UniformFiltrationExistence → boundedSubdatumTransfer
def gradedFamilyOfInputs : Prop := BoundedThetaSetupExists → boundedCoordinateWitness → thetaHeightFromCommutingMatrices → polynomialMatrixSquareRoot → boundedSubdatumTransfer → fixedPointRationalApprox → SmallPointGapAndCounting → UniformFiltrationExistence → coordinateDependenceTransfer → holomorphicQuotientIsModular → vanishingAtSmallPointsCriterion → boundedPointVanishingCriterion → ModularApproximation → siegelKernelSpanBound → BoundedSeminormKernelGenerators → existsGradedFamily
def boundedHeightBasisOfInputs : Prop := BoundedThetaSetupExists → SmallPointGapAndCounting → UniformFiltrationExistence → boundedPointVanishingCriterion → ModularApproximation → existsGradedFamily → siegelKernelSpanBound → boundedHeightBasis
def thetaFrameAssembly : Prop := GaloisTransportOfLieDomains → LevelThreeSpecialSetSpec → holomorphicQuotientIsModular → ∀ S, thetaFrameFromSpanningSections S
def integralDerivationConsequence : Prop := heightSubmodule → logDerivIntegralityExtends
def uniformFromCore : Prop := ∀ S, boundedSectionSpan → boundedPointVanishingCriterion → boundedHeightBasis → thetaFrameFromSpanningSections S → RationalImageAndCanonicalHeightBound S → boundedIntegralityClosure → existsGoodWronskianScalar → heightBound24 → crossIntegralityBound → uniformDimensionWitnessBound → embeddingFactorizationBound → ModelProjectiveEmbeddingBounds S

end PureShimura2.SubdataAndModularForms
