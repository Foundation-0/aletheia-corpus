/- Reading edition
Defines the domain distance, kernel ratios and holomorphy in charts. States kernel axioms,
metric comparison estimates, lattice packing, invariant measures, local agreement of
forms, reduction-theory minima and sublattice volume contraction, with combining
implications.
-/

import P.PureShimura.Z.ZilberPinkSubdatumAndModularFormStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open MeasureTheory Metric

section
variable (D : Datum2)
def domainSeparation (y x : Vec2 D.n ℝ) : ℝ := hPolar D y (x - y)
def rho2 (x y : Vec2 D.n ℝ) : ℝ := blockMinGram D x * blockMinGram D y / ‖D.idx5 (tensor2 D y) x‖ ^ 2
def intCast_mulVec_eq (k : ℕ) (f : Vec2 D.n ℝ → ℂ) (y x : Vec2 D.n ℝ) : ℂ := f x * D.idx5 (tensor2 D y) x ^ k / √(blockMinGram D y ^ k)
def realScaledPeriod (g : SquareMatrix D.n ℝ) (x : Vec2 D.n ℝ) : ℂ := D.idx5 (g.map ofReal) x
def IsAdmissible14 (t : SquareMatrix D.n ℝ) (y : Vec2 D.n ℝ) : Prop := hasFamilySizeWithAdvice D t ∧ t * t = 1 ∧ t *ᵥ y = y ∧ y ∈ D.X
def isHolomorphicInChart (y : Vec2 D.n ℝ) (A : Set (Vec2 D.n ℝ)) (f : Vec2 D.n ℝ → ℂ) : Prop :=
  ∃ φ, DifferentiableOn ℂ φ (D.co y '' A) ∧ ∀ x ∈ A, f x = φ (D.co y x)
end
def forAllBoundedDimensions (P : ℕ → Datum2 → Prop) : Prop := ∀ n, ∃ c : ℕ, 0 < c ∧ ∀ D : Datum2, D.n ≤ n → P c D

def HasPairedFlagTransfer : Prop := ∀ (D₁ D : Datum2) g, isLieEmbeddingWithBasepoint D₁ D g → Set.BijOn (g *ᵥ ·) D₁.X D.X ∧ (∀ y v, hPolar D (g *ᵥ y) (g *ᵥ v) = hPolar D₁ y v) ∧
  (∀ y x, D.co (g *ᵥ y) (g *ᵥ x) = g.map ofReal *ᵥ D₁.co y x) ∧ (∀ f, D.IsHolomorphicAtIdentity f ↔ D₁.IsHolomorphicAtIdentity fun x => f (g *ᵥ x)) ∧
  ∃ j ∈ D₁.polynomialGrowthFunctions, (fun x => (j x)⁻¹) ∈ D₁.polynomialGrowthFunctions ∧ (∀ x ∈ D₁.X, ‖j x‖ ^ 2 * blockMinGram D (g *ᵥ x) = blockMinGram D₁ x ∧ ∀ y ∈ D₁.X,
    D.idx5 (tensor2 D (g *ᵥ y)) (g *ᵥ x) * j x * star (j y) = D₁.idx5 (tensor2 D₁ y) x) ∧ ∀ h₁ h, h * g = g * h₁ → (hasFamilySizeWithAdvice D h ↔ hasFamilySizeWithAdvice D₁ h₁) ∧
      (h ∈ FrameworkConditions D ↔ h₁ ∈ FrameworkConditions D₁) ∧ (hasFamilySizeWithAdvice D h → ∀ x ∈ D₁.X, realScaledPeriod D h (g *ᵥ x) * j x = j (h₁ *ᵥ x) * realScaledPeriod D₁ h₁ x)
def ModelDimensionFormula : Prop := ∀ D : Datum2, ∀ y ∈ D.X, (∀ f, D.IsHolomorphicAtIdentity f ↔ isHolomorphicInChart D y D.X f) ∧ D.idx5 (tensor2 D y) y = blockMinGram D y ∧ (∀ x ∈ D.X,
  D.idx5 (tensor2 D y) x = star (D.idx5 (tensor2 D x) y) ∧ D.idx5 (tensor2 D y) x ≠ 0 ∧ domainSeparation D y x = domainSeparation D x y ∧ ∀ g, hasFamilySizeWithAdvice D g →
    D.idx5 (tensor2 D (g *ᵥ y)) (g *ᵥ x) * realScaledPeriod D g x * star (realScaledPeriod D g y) = D.idx5 (tensor2 D y) x) ∧ ∀ θ : ℝ, ∀ x ∈ D.X,
      D.co y (NormedSpace.exp (θ • ad D.L ℝ y) *ᵥ x) = exp (-(θ * I)) • D.co y x
def QuadraticFieldExtensionBound : Prop := ∀ D : Datum2, IsClosed (FrameworkConditions D) ∧ (∀ x, NormedSpace.exp (ad D.L ℝ x) ∈ FrameworkConditions D) ∧
  (∀ g ∈ FrameworkConditions D, hasFamilySizeWithAdvice D g ∧ g⁻¹ ∈ FrameworkConditions D ∧ ∀ h ∈ FrameworkConditions D, g * h ∈ FrameworkConditions D) ∧
  (∀ O ∈ nhds 0, (fun x => NormedSpace.exp (ad D.L ℝ x)) '' O ∈ nhdsWithin 1 {g | N.isAutomorphismMatrix D g}) ∧ ∀ y ∈ D.X,
    (∀ R, IsCompact {g ∈ FrameworkConditions D | domainSeparation D y (g *ᵥ y) ≤ R}) ∧ IsPreconnected {g ∈ FrameworkConditions D | g *ᵥ y = y} ∧
    (∀ x ∈ D.X, ∃ v ∈ D.pp y, x = NormedSpace.exp (ad D.L ℝ v) *ᵥ y ∧ ∀ t, hasFamilySizeWithAdvice D t → t *ᵥ x = x → t *ᵥ y = y → t *ᵥ v = v) ∧
    ∀ t, IsAdmissible14 D t y → ∀ O ∈ nhds (1 : SquareMatrix D.n ℝ), ∀ᶠ l in nhds t, N.isAutomorphismMatrix D l → l * l = 1 → ∃ u ∈ FrameworkConditions D ∩ O, l * u = u * t
def NumericalBounds : Prop := forAllBoundedDimensions fun c D => ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < rho2 D x y ∧ rho2 D x y * (1 + domainSeparation D y x / c) ≤ 1 ∧
  1 ≤ rho2 D x y * (1 + domainSeparation D y x) ^ c ∧ (∀ v, hPolar D x v ≤ (1 + √(domainSeparation D y x)) ^ c * hPolar D y v) ∧
  (∀ T : ℝ, (∀ v, hPolar D x v ≤ T * hPolar D y v) → 0 ≤ T → domainSeparation D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.twistedKillingForm y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (domainSeparation D y x) ∧ hPolar D y y ≤ c ∧
  ∀ v w, hPolar D y (ad D.L ℝ v *ᵥ w) ≤ hPolar D y v * hPolar D y w ∧ (v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ w) ^ 2 ≤ hPolar D y v * hPolar D y w
structure LocalAlgebraicChart (c : ℕ) (D : Datum2) (t : SquareMatrix D.n ℝ) (y : Vec2 D.n ℝ) {d : ℕ} (β : (Fin d → ℂ) →L[ℂ] Vec2 D.n ℂ)
    (χ : (Fin d → ℂ) → Vec2 D.n ℝ) : Prop where
  pieceRange : ∀ ξ, ξ ∈ Set.range β ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ
  pt : ∀ a ∈ ball 0 1, χ a ∈ IsTrivialOn D t ∧ D.co y (χ a) = β a ∧ ∀ b ∈ ball 0 1, ‖a - b‖ ^ 2 ≤ c * domainSeparation D (χ a) (χ b) ∧
    domainSeparation D (χ a) (χ b) ≤ ‖a - b‖ ^ 2
  jet_block_map_eq_top : χ 0 = y ∧ ∀ x ∈ IsTrivialOn D t, c * domainSeparation D y x < 1 → x ∈ χ '' ball 0 1
  oddSymmetry : ∀ a ∈ ball 0 1, χ (-a) = N.exceptionRateNNReal D y *ᵥ χ a
def RankStatement : Prop := forAllBoundedDimensions fun c D => ∀ t y, IsAdmissible14 D t y → ∃ d ≤ domainComplexDimension D, (t = 1 → d = domainComplexDimension D) ∧ ∃ β χ, LocalAlgebraicChart c D t y (d := d) β χ
def latticePointPackingBound : Prop := ∀ n (Q : SquareMatrix n ℝ) (R : ℝ) (s : Finset (Vec2 n ℝ)), Q.PosDef → 0 ≤ R → (∀ v ∈ s, v ⬝ᵥ Q *ᵥ v ≤ R ^ 2 ∧
  ∀ w ∈ s, v ≠ w → 1 ≤ (v - w) ⬝ᵥ Q *ᵥ (v - w)) → (s.card : ℝ) ≤ (2 * R + 1) ^ n
def chartVolumeAssembly : Prop := ModelDimensionFormula → NumericalBounds → RankStatement → LipschitzNormBound
def uniformAuxiliaryChartBounds : Prop := forAllBoundedDimensions fun c D => ∀ (δ R : ℝ) (k : ℕ) (s : Finset (Vec2 D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
  (∀ y ∈ s, y ∈ D.X ∧ R ≤ domainSeparation D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ domainSeparation D y y') →
    ∑ y ∈ s, √(rho2 D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
def kernelSumAssembly : Prop := ModelDimensionFormula → NumericalBounds → latticePointPackingBound → uniformAuxiliaryChartBounds
def boundedBasisAndDisplacement : Prop := forAllPeriodPoints fun c D X => ∀ (M Z : ℕ) y, IsReduced2 D Z y → (∃ P : IntGL D.n, ∀ i, hPolar D y (countable_algebraicClosure_rat (matrixCentralizer (P.1ᵀ i))) ≤ (X + Z + 2) ^ c) ∧
  ∀ γ ∈ D.level2 M, γ ≠ 1 → 3 ∣ M → 1 ≤ (X + Z + 2) ^ c * domainSeparation D y (act2 γ y) ∧ M ≤ (X + Z + 2) ^ c * (1 + domainSeparation D y (act2 γ y)) ^ c
def peakFunctionAssembly : Prop := ModelDimensionFormula → NumericalBounds → uniformAuxiliaryChartBounds → boundedBasisAndDisplacement → LocalApproximation

abbrev hasGraphSizeBound (n : ℕ) := Fin n → Fin n → ℝ
def isInvariantGroupMeasure (D : Datum2) (ν : Measure (hasGraphSizeBound D.n)) : Prop := ν (FrameworkConditions D)ᶜ = 0 ∧ (∀ h ∈ FrameworkConditions D, ν.map (fun g => (h * of g : SquareMatrix D.n ℝ)) = ν) ∧
  ∀ r > 0, 0 < ν {g | domainSeparation D D.y₀ (of g *ᵥ D.y₀) ≤ r} ∧ ν {g | domainSeparation D D.y₀ (of g *ᵥ D.y₀) ≤ r} < ⊤
def liftStatement : Prop := QuadraticFieldExtensionBound → ∀ D, ∃ ν, isInvariantGroupMeasure D ν
def TwistedTorsionFiberOfHeightBounds : Prop := ∀ D ν, isInvariantGroupMeasure D ν → ∃ C : ℝ, ∀ ε > 0, ∃ (R : ℝ) (c : ℕ), ∀ k ≥ c,
  let w := fun g : hasGraphSizeBound D.n => blockMinGram D (of g *ᵥ D.y₀) ^ k
  Integrable (fun g => √(w g)) ν ∧ 0 < ∫ g, w g ∂ν ∧ ∫ g, √(w g) ∂ν ≤ C * ∫ g, w g ∂ν ∧
    ∫ g in {g | R ≤ k * domainSeparation D D.y₀ (of g *ᵥ D.y₀)}, √(w g) ∂ν ≤ ε * ∫ g, w g ∂ν
def kernelIntegralAssembly : Prop := ModelDimensionFormula → QuadraticFieldExtensionBound → NumericalBounds → latticePointPackingBound → TwistedTorsionFiberOfHeightBounds
def LocalIntegrality2 : Prop := ∀ (e : ℕ), ∀ ε > 0, ∃ δ > 0, ∀ Ψ : (Fin e → ℂ) → ℂ, (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ ε
def step2 (D : Datum2) (t : Fin 2 → SquareMatrix D.n ℝ) : Prop := (∀ i, IsAdmissible14 D (t i) D.y₀) ∧ ∀ v ∈ D.pp D.y₀, (∀ i, t i *ᵥ v = -v) → v = 0
def transverseIntersectionBound : Prop := ∀ D t, step2 D t → ∃ C : ℝ, ∀ᶠ u in nhds (1 : Fin 2 → SquareMatrix D.n ℝ), (∀ i, u i ∈ FrameworkConditions D) → ∃ x,
  (∀ i, x ∈ (u i *ᵥ ·) '' IsTrivialOn D (t i)) ∧ domainSeparation D D.y₀ x ≤ C * ∑ i, domainSeparation D D.y₀ (u i *ᵥ D.y₀)
def UniformlyHolds (D : Datum2) (t : Fin 2 → SquareMatrix D.n ℝ) (η : ℝ) (k : ℕ)
    (P : ∀ {ι : Type}, (ι → SquareMatrix D.n ℝ) → (ι → Vec2 D.n ℝ → ℂ) → Vec2 D.n ℝ → Prop) (r : ℝ) : Prop :=
  ∀ Ω (ι : Type) s l K (f : ι → Vec2 D.n ℝ → ℂ), IsCoveringData D t Ω η (1 / k) s l K →
    (∀ a, D.IsHolomorphicAtIdentity (f a) ∧ ∀ y ∈ IsTrivialOn D (l a), norm2 D k (f a) y ≤ 1) → (∀ a b, ∀ y ∈ K a b, f a y = f b y) →
    ∀ y ∈ D.X, (∀ x, approxClosure D r x y → x ∈ Ω) → P l f y
def localFormAgreement : Prop := ∀ D t η, step2 D t → 0 < η → ∀ C : ℝ, ∀ ε > 0, ∃ c : ℕ, ∀ k ≥ c, UniformlyHolds D t η k (fun l f y => ∀ a b,
  ∀ x ∈ IsTrivialOn D (l a), ∀ x' ∈ IsTrivialOn D (l b), k ^ 2 * domainSeparation D y x ≤ C → k ^ 2 * domainSeparation D y x' ≤ C →
    ‖intCast_mulVec_eq D k (f a) y x - intCast_mulVec_eq D k (f b) y x'‖ ≤ ε) 0
def localAgreementAssembly : Prop := HasPairedFlagTransfer → ModelDimensionFormula → QuadraticFieldExtensionBound → NumericalBounds → RankStatement → transverseIntersectionBound → localFormAgreement
def uniformApprox : Prop := ∀ D t η, step2 D t → 0 < η → ∀ R : ℝ, ∃ C : ℝ, ∀ ε > 0, ∃ c : ℕ, ∀ k ≥ c, UniformlyHolds D t η k (fun l f y => ∃ φ,
  isHolomorphicInChart D y {x ∈ D.X | k * domainSeparation D y x < R} φ ∧ ∀ x ∈ D.X, k * domainSeparation D y x < R → ‖φ x‖ ≤ C ∧
    ∀ a, x ∈ IsTrivialOn D (l a) → ‖intCast_mulVec_eq D k (f a) y x - φ x‖ ≤ ε) 1
def localApproxAssembly : Prop := HasPairedFlagTransfer → ModelDimensionFormula → QuadraticFieldExtensionBound → NumericalBounds → RankStatement → LocalIntegrality2 → localFormAgreement → uniformApprox
def FiberDegreeConstancy : Prop := ∀ D : Datum2, ∃ C : ℝ, ∀ ε > 0, ∃ (R : ℝ) (c : ℕ), ∀ k ≥ c, ∀ Φ : hasGraphSizeBound D.n → ℂ, Measurable Φ → (∀ g, ‖Φ g‖ ≤ 1) →
  ∃ u, D.IsHolomorphicAtIdentity u ∧ ∀ h ∈ FrameworkConditions D, norm2 D k u (h *ᵥ D.y₀) ≤ C ∧
    ((∀ g ∈ FrameworkConditions D, Φ (h * g : SquareMatrix D.n ℝ) = Φ g) → ∀ y ∈ D.X, u (h *ᵥ y) = realScaledPeriod D h y ^ k * u y) ∧ ∀ φ (δ : ℝ),
      isHolomorphicInChart D D.y₀ {x ∈ D.X | k * domainSeparation D D.y₀ x < R} φ → (∀ g ∈ FrameworkConditions D, k * domainSeparation D D.y₀ (g *ᵥ D.y₀) < R →
        ‖Φ (h * g : SquareMatrix D.n ℝ) * realScaledPeriod D g D.y₀ ^ k - φ (g *ᵥ D.y₀)‖ ≤ δ) →
      ‖u (h *ᵥ D.y₀) / realScaledPeriod D h D.y₀ ^ k - φ D.y₀‖ ≤ δ + ε * (1 + ‖φ D.y₀‖)
def averagingAssembly : Prop := ModelDimensionFormula → QuadraticFieldExtensionBound → NumericalBounds → liftStatement → TwistedTorsionFiberOfHeightBounds → FiberDegreeConstancy
def reductionChain2 : Prop := HasPairedFlagTransfer → ModelDimensionFormula → QuadraticFieldExtensionBound → NumericalBounds → RankStatement → uniformApprox → FiberDegreeConstancy → UniformApproximationBound2

def hRelation3 {n j : ℕ} (Q : SquareMatrix n ℝ) (B : Matrix (Fin n) (Fin j) ℝ) : ℝ := (Bᵀ * Q * B).det
def AdmissibilityAlongDisc : Prop := ∀ n j (Q S : SquareMatrix n ℝ) (B : Matrix (Fin n) (Fin j) ℝ), Q.PosDef → (Q * S).PosDef → B.rank = j →
  hRelation3 Q B ^ 2 ≤ hRelation3 (Q * S) B * hRelation3 (Q * S⁻¹) B ∧ (hRelation3 (Q * S) B * hRelation3 (Q * S⁻¹) B ≤ hRelation3 Q B ^ 2 → ∃ A : SquareMatrix j ℝ, S * B = B * A)
def successiveMinimum {n : ℕ} (Q : SquareMatrix n ℝ) (j : ℕ) : ℝ := ⨅ B : {B : Matrix (Fin n) (Fin j) ℤ // B.rank = j}, hRelation3 Q (B.1.map Int.cast)
def HeightFiniteness : Prop := ∀ n, ∃ c : ℝ, 1 ≤ c ∧ ∀ Q : SquareMatrix n ℝ, Q.PosDef → ∃ (P : IntGL n) (χ : Fin n → ℝ), Monotone χ ∧
  Siegel2.LaurentPoly c⁻¹ ((Siegel2.intMatrixToReal2 P.1)ᵀ * Q * Siegel2.intMatrixToReal2 P.1) χ ∧ ∀ j (h : j ≤ n), ∏ i, χ (Fin.castLE h i) ≤ c * successiveMinimum Q j ∧
    successiveMinimum Q j ≤ c * ∏ i, χ (Fin.castLE h i) ∧ ∀ (T : ℝ) (Q' : SquareMatrix n ℝ), Q'.PosDef → (T • Q - Q').PosSemidef → successiveMinimum Q' j ≤ T ^ j * successiveMinimum Q j ∧
      ((T • Q' - Q).PosSemidef → (∀ i i' : Fin n, i.1 < j → j ≤ i'.1 → c * T ^ (2 * n) * χ i ≤ χ i') →
        successiveMinimum Q' j = hRelation3 Q' ((Siegel2.intMatrixToReal2 P.1).submatrix id (Fin.castLE h)))
def isotropicDecay : Prop := ∀ (D : Datum2) (t P : SquareMatrix D.n ℝ), IsAdmissible14 D t D.y₀ → (∀ W : Submodule ℝ (Vec2 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧
  x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp D.y₀, t *ᵥ v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) → P * P = P →
  (∀ x, P * ad D.L ℝ x = ad D.L ℝ x * P) → ∀ c d β χ, LocalAlgebraicChart c D t D.y₀ (d := d) β χ → ∃ r s η : ℝ, 0 < r ∧ r < 1 ∧ 0 < s ∧
    0 < η ∧ ∀ ζ : ℂ, ‖ζ‖ = r →
    ∀ j (B : Matrix (Fin D.n) (Fin j) ℝ), B.rank = j → Bᵀ * killingMatrix2 D.L ℝ * B = 0 → (∃ A : SquareMatrix j ℝ, P * B = B * A) → P * B ≠ 0 →
      0 < d ∧ ∑ p : Fin d × Fin 4, hRelation3 (D.twistedKillingForm (χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) B ^ (-s : ℝ) ≤
        (1 - η) * (4 * d) * hRelation3 (D.twistedKillingForm D.y₀) B ^ (-s : ℝ)
def contractionFromAdmissibility : Prop := QuadraticFieldExtensionBound → AdmissibilityAlongDisc → isotropicDecay
def boundedUnitGenerators : Prop := forAllPeriodPoints fun c D X => IsField (Algebra.adjoin ℚ (boundedIntegralGeneratorData D)) ∧ ∃ S : Set (SquareMatrix D.n ℤ),
  (Submodule.span ℚ (Transfer4.queryKey '' S) : Set (SquareMatrix D.n ℚ)) = boundedIntegralGeneratorData D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    hPolar D y (ω.map Int.cast *ᵥ v) ≤ (X + 2) ^ c * hPolar D y v
def genericPairAssembly : Prop := HasPairedFlagTransfer → ModelDimensionFormula → QuadraticFieldExtensionBound → NumericalBounds → RankStatement → HeightFiniteness → isotropicDecay → boundedUnitGenerators → IsGenericPair

end PureShimura2.SubdataAndModularForms
