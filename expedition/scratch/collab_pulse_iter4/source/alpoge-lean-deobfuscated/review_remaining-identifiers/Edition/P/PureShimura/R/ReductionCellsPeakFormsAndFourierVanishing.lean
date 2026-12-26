/- Reading edition
Defines Siegel-type cells using integral flags and log-separated weights. States cell
covering, eigenspace bounds, periodic decay, Poincaré series convergence, Fourier
coefficient vanishing and dimension bounds, plus the implications assembling them.
-/

import P.PureShimura.A.ArithmeticGroupRigidityInputs
import P.PureShimura.A.ArithmeticQuotientAxiomChain

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open Metric Filter Topology

def frameZeroSet {n : ℕ} (v : Vec2 n ℤ) : Vec2 n ℝ := countable_algebraicClosure_rat (matrixCentralizer v)
def boundedIntegralKernelStatement : Prop := ∀ n, ∃ c : ℕ, ∀ (B : ℕ) (R : Set (Vec2 n ℤ)), (∀ r ∈ R, ∀ i, |r i| ≤ B) → ∃ v : Fin n → Vec2 n ℤ,
  (∀ j, (∀ i, |v j i| ≤ (B + 2) ^ c) ∧ ∀ r ∈ R, r ⬝ᵥ v j = 0) ∧ (∀ x : Vec2 n ℝ, (∀ r ∈ R, frameZeroSet r ⬝ᵥ x = 0) →
    x ∈ Submodule.span ℝ (Set.range fun j => frameZeroSet (v j))) ∧ ∀ K : SquareMatrix n ℤ, (∀ i j, |K i j| ≤ B) → Kᵀ = K →
    (∀ x, (∀ r ∈ R, r ⬝ᵥ x = 0) → (∀ j, x ⬝ᵥ K *ᵥ v j = 0) → x = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (B + 2) ^ c ∧
      ∀ a : Vec2 n ℤ, ∃ b, (∀ r ∈ R, r ⬝ᵥ b = 0) ∧ ∀ j, (N • a - b) ⬝ᵥ K *ᵥ v j = 0
def CharacterizationStatement : Prop := forAllBoundedDimensions fun c D => ∀ x ∈ D.X, ∀ v, c * domainSeparation D x v ≤ 1 → ∃ x' ∈ D.X, domainSeparation D x x' ≤ c * domainSeparation D x v ∧
  (∀ y ∈ D.X, ad D.L ℝ v *ᵥ y = 0 ↔ y = x') ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x' *ᵥ w = 0
def fixedPointApproxAssembly : Prop := NumericalBounds → boundedBasisAndDisplacement → boundedIntegralKernelStatement → CharacterizationStatement → fixedPointRationalApprox
def pointCountingAssembly : Prop := NumericalBounds → boundedBasisAndDisplacement → SmallPointGapAndCounting

def logGapApproximation : Prop := ∀ (ι : Type) [Fintype ι], ∃ c₀ : ℕ, ∀ C : ℕ, ∃ e : Fin c₀ → ℕ, ∀ (τ : ℝ) (l : ι → ℝ), 0 < τ →
  ∃ (s : Fin c₀) (a : ι → ℤ) (φ : ι → ℝ), 0 < e s ∧ (∀ i, |l i - φ i| ≤ e s * τ) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∑ i, m i * φ i = 0) ∧ (0 < ∑ i, m i * a i → C * e s * τ ≤ ∑ i, m i * φ i)
def filtrationSubspace {n : ℕ} (P : IntGL n) (a : Fin n → ℤ) (b : ℤ) : RationalSubspace n := Submodule.span ℚ ((fun i => matrixCentralizer (P.1ᵀ i)) '' {i | b ≤ a i})
structure CellAssignment (D : Datum2) (T C : ℕ) (y y₁ h : Vec2 D.n ℝ) : Prop where
  pt : 2 ≤ T ∧ IsReduced2 D T y₁ ∧ h ∈ D.pp y₁ ∧ y = NormedSpace.exp (ad D.L ℝ h) *ᵥ y₁
  exists_bounded_lift2 : ∃ (P : IntGL D.n) (a : Fin D.n → ℤ) (ψ : ℤ → ℝ), N.Filtration2 D (filtrationSubspace P a) ∧ (∀ i, hPolar D y₁ (frameZeroSet (P.1ᵀ i)) ≤ T ∧
    ad D.L ℝ h *ᵥ frameZeroSet (P.1ᵀ i) - ψ (a i) • frameZeroSet (P.1ᵀ i) ∈ project2 (filtrationSubspace P a (a i + 1))) ∧ ψ 0 = 0 ∧
    ∀ b ∈ insert 0 (Set.range a), ∀ c ∈ insert 0 (Set.range a), c < b → C * Real.log T ≤ ψ b - ψ c
def cellCoverExists : Prop := ∀ n, ∃ c₀ : ℕ, ∀ C : ℕ, forAllPeriodPoints fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯,
  X + 2 ≤ T ∧ T ≤ (X + 2) ^ c ∧ ∃ y₁ h, CellAssignment D T C y y₁ h
def cellCoverAssembly : Prop := NumericalBounds → logGapApproximation → cellCoverExists
def cellRespectsInvolutions : Prop := forAllBoundedDimensions fun c D => ∀ T C y y₁ h t, c ≤ C → CellAssignment D T C y y₁ h → hasFamilySizeWithAdvice D (realSquareMatrix t) → hasBoundedDenominator T t → reindexRat t y = y → reindexRat t h = h
def cellEigenspaceBounds : Prop := forAllBoundedDimensions fun c D => ∀ T C y y₁ h s τ κ, 0 < C → CellAssignment D T C y y₁ h → Lie.OrthogonalTripotentDecomposition D.L y₁ h (s := s) τ κ →
  (∀ j, C * Real.log T ≤ τ j) ∧ (∀ μ : ℝ, ∃ S : Set (Vec2 D.n ℤ), (∀ v ∈ S, hPolar D y₁ (frameZeroSet v) ≤ T ^ c) ∧
    ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν = Submodule.span ℝ (frameZeroSet '' S)) ∧
  (∃ b : D.NilpotentConeData, EntrywiseAnalyticAt.CuspDirectionData b y₁ (∑ j, κ j) ∧ ∀ j, hPolar D y₁ (frameZeroSet (b.N j)) ≤ T ^ c) ∧ ∀ t, 0 < s → hasFamilySizeWithAdvice D (realSquareMatrix t) → t * t = 1 → hasBoundedDenominator T t →
    reindexRat t y₁ = y₁ → reindexRat t h = h → ∃ (a : D.NilpotentConeData) (j : Fin a.m), reindexRat t (frameZeroSet (a.N j)) = frameZeroSet (a.N j) ∧ T ^ C * hPolar D y (frameZeroSet (a.N j)) ≤ T ^ c
def cellEigenspaceAssembly : Prop := NumericalBounds → boundedIntegralKernelStatement → cellEigenspaceBounds
def ambientConeFromCells : Prop := cellCoverExists → cellRespectsInvolutions → cellEigenspaceBounds → UniformFiltrationExistence
def chainStatement : Prop := NumericalBounds → latticePointPackingBound → cellCoverExists → OrbitCountingBound
def nearbyBoundedFixedPoint : Prop := forAllPeriodPoints fun c D X => ∀ B l y, D.EquivariantBasisChanges D l → hasBoundedDenominator B l → y ∈ IsTrivialOn D (realSquareMatrix l) → ∃ y₁ ∈ IsTrivialOn D (realSquareMatrix l),
  IsReduced2 D ((X + B + 2) ^ c) y₁ ∧ ∀ Z, IsReduced2 D Z y → domainSeparation D y₁ y ≤ (X + B + Z + 2) ^ c
def nearbyFixedPointAssembly : Prop := NumericalBounds → cellCoverExists → cellRespectsInvolutions → nearbyBoundedFixedPoint

def periodicDecayBound : Prop := ∀ (F : ℂ → ℂ) (s p M : ℝ), 0 < s → 0 < p → DifferentiableOn ℂ F {z | -2 * s < z.im} →
  (∀ z, -2 * s < z.im → F (z + p) = F z) → (∀ z : ℂ, z.im = -s → ‖F z‖ ≤ M) → Tendsto F (comap im atTop) (𝓝 0) →
    ‖F 0‖ ≤ M * Real.exp (-(2 * Real.pi * s / p))
def effectiveRealTailBounds : Prop := forAllBoundedDimensions fun c D => ∀ (a : D.NilpotentConeData) (j : Fin a.m) (s : ℝ), ∀ y ∈ D.X, 0 < s → c * s ^ 2 * hPolar D y (frameZeroSet (a.N j)) ≤ 1 →
  ∃ (β : ℂ → Vec2 D.n ℝ) (p : ℝ → ℝ), Tendsto p atTop atTop ∧ 1 / 2 ≤ p (-s) ∧
    (∀ f, D.IsHolomorphicAtIdentity f → DifferentiableOn ℂ (fun z => f (β z)) {z | -2 * s < z.im}) ∧ ∀ z : ℂ, -2 * s < z.im →
      D.IsAdjointDomainShift (a.coordVal (Pi.single j z)) y (β z) ∧ blockMinGram D (β z) * ‖D.idx5 (D.e2 (a.coordVal (Pi.single j z))) y‖ ^ 2 = p z.im * blockMinGram D y
def realTailBoundsAssembly : Prop := ModelDimensionFormula → NumericalBounds → RankStatement → effectiveRealTailBounds
def quotientDecayAssembly : Prop := HasPairedFlagTransfer → cellCoverExists → cellRespectsInvolutions → cellEigenspaceBounds → periodicDecayBound → effectiveRealTailBounds → boundedQuotientFamily

def AlgebraicSeriesCoeffHeightBound : Prop := forAllBoundedDimensions fun c D => ∀ T y y₁ h M, CellAssignment D T c y y₁ h → 3 ∣ M → T ^ c ≤ M → ∃ E, D.IsAutomorphicForm M c E ∧
  1 ≤ norm2 D c E y * √(rho2 D y y₁ ^ c) ∧ ∀ Z x, IsReduced2 D Z x → norm2 D c E x ≤ (T + Z) ^ c ^ 2
def invariantSubspaceNormBound : Prop := ∀ (D : Datum2) y h s τ κ (m : ℕ) (W : Submodule ℝ ((Fin m → Fin D.n) → ℝ)) (χ : ℝ), y ∈ D.X →
  Lie.OrthogonalTripotentDecomposition D.L y h (s := s) τ κ → (∀ w ∈ W, EntrywiseAnalyticAt.G.tensorDerivation (Fin m) (ad D.L ℝ h) *ᵥ w = χ • w ∧ ∀ (ν : ℝ) x, 0 ≤ ν →
    ad D.L ℝ (∑ j, κ j) *ᵥ x = ν • x → EntrywiseAnalyticAt.G.tensorDerivation (Fin m) (ad D.L ℝ x) *ᵥ w ∈ W) → ∃ V ≥ W,
    (∀ γ ∈ D.level2 3, ∀ v ∈ V, EntrywiseAnalyticAt.G.rho2 (Fin m) (realSquareMatrix (queryKey γ)) *ᵥ v ∈ V) ∧ ∀ v ∈ V, v ⬝ᵥ EntrywiseAnalyticAt.G.rho2 (Fin m) (D.twistedKillingForm y) *ᵥ v ≤
      Real.exp (2 * χ) * (v ⬝ᵥ EntrywiseAnalyticAt.G.rho2 (Fin m) (D.twistedKillingForm (NormedSpace.exp (ad D.L ℝ h) *ᵥ y)) *ᵥ v)
def invariantSubspaceAssembly : Prop := QuadraticFieldExtensionBound → CongruenceZariskiDensity → invariantSubspaceNormBound
def peakFormAssembly : Prop := ModelDimensionFormula → NumericalBounds → latticePointPackingBound → boundedIntegralKernelStatement → cellEigenspaceBounds → invariantSubspaceNormBound → AlgebraicSeriesCoeffHeightBound
def BoundTransferStatement : Prop := ∀ (D : Datum2) (T M k : ℕ) f, 0 < M → D.IsAutomorphicForm M k f → ∃ C : ℝ, ∀ y y₁ h, CellAssignment D T 1 y y₁ h →
  norm2 D k f y * √(rho2 D y y₁ ^ k) ≤ C
def ProductLowerBound : Prop := ∀ (r : ℕ) (G : Type) [Fintype G] (A : G → SquareMatrix r ℂ), (∀ g, (A g).det ≠ 0) → ∃ (s : Finset (Vec2 r ℂ)) (C : ℝ),
  ∀ x : Vec2 r ℂ, ‖x‖ ^ Fintype.card G ≤ C * ∑ b ∈ s, ‖∏ g, b ⬝ᵥ A g *ᵥ x‖
def dominatingFormsFromPeaks : Prop := NumericalBounds → cellCoverExists → AlgebraicSeriesCoeffHeightBound → BoundTransferStatement → ProductLowerBound → finiteCover

def HasHolomorphicBoundaryBound {e : ℕ} (Ω : Set (Fin e → ℂ)) (a : ℕ) (f : (Fin e → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧ ∃ C : ℝ, ∀ z ∈ Ω, ‖f z‖ * infDist z Ωᶜ ^ a ≤ C
def hadamardDivisionGrowth : Prop := ∀ e (Ω : Set (Fin e → ℂ)) a f, IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω → 0 ∈ Ω → 0 < a → HasHolomorphicBoundaryBound Ω a f →
  ∃ g : Fin e → _, (∀ j, HasHolomorphicBoundaryBound Ω a (g j)) ∧ ∀ z ∈ Ω, f z = f 0 + ∑ j, z j * g j z
def growthFunctionVanishingOnZeros : Prop := ∀ e (Ω : Set (Fin e → ℂ)) a m μ (l : Fin m → (Fin e → ℂ) → ℂ), IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω →
  0 ∈ Ω → 0 < a → (∀ i, HasHolomorphicBoundaryBound Ω a (l i)) → (∀ j, ∃ b : Fin m → (Fin e → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧
    ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * l i z) → ∃ G, HasHolomorphicBoundaryBound Ω (m * a) G ∧ G 0 ≠ 0 ∧ ∀ z ∈ Ω, z ≠ 0 → (∀ i, l i z = 0) → G z = 0
def vanishingFunctionFromDivision : Prop := hadamardDivisionGrowth → growthFunctionVanishingOnZeros
def growthEstimate2 : Prop := forAllBoundedDimensions fun c D => (∀ M k f, 0 < M → D.IsAutomorphicForm M k f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (c * k)) ∧
  ∀ β, ExpansionTermIndex D β → ∃ C : ℝ, ∀ y ∈ D.X, ∀ z : Fin (domainComplexDimension D) → ℂ, D.co D.y₀ y = ∑ i, z i • β i → 0 < domainComplexDimension D →
    let d := infDist z {w | ∑ i, w i • β i ∉ D.co D.y₀ '' D.X}
    (1 + ‖y‖) * d ≤ C ∧ 1 ≤ C * (1 + ‖y‖) * d
def poincareSeriesConverges : Prop := forAllBoundedDimensions fun c D => ∀ M a k h (C : ℝ), 0 < M → 3 ∣ M → D.IsHolomorphicAtIdentity h → (∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) →
  c * (a + 1) ≤ k → D.IsAutomorphicForm M k (HasLocalProductExpansion.tensorEval D (D.level2 M) k h) ∧ Control D k (HasLocalProductExpansion.tensorEval D (D.level2 M) k h) ∧ ∀ y ∈ D.X, ∀ v, D.pm D.y₀ *ᵥ v = v →
    HasSum (fun γ : D.level2 M => directionalDeriv D v (EntrywiseAnalyticAt.certificateBoxes D γ.1 k h) y) (directionalDeriv D v (HasLocalProductExpansion.tensorEval D (D.level2 M) k h) y)
def poincareSeriesAssembly : Prop := ModelDimensionFormula → NumericalBounds → uniformAuxiliaryChartBounds → poincareSeriesConverges
def derivationFromRelationsAssembly : Prop := ThetaBaseExistence → growthFunctionVanishingOnZeros → growthEstimate2 → poincareSeriesConverges → DerivationFromBoundedRelations

def unitEscapesFunctional : Prop := ∀ (D : Datum2) (a : D.NilpotentConeData) (j : Fin a.m), isIrreducibleDatum D → HasNonscalarAdjointCommutant D → ∀ φ : SquareMatrix D.n ℚ →ₗ[ℚ] ℚ, φ 1 < 0 → ∀ m : ℚ,
  ∃ γ ∈ D.level2 3, ∃ ε ∈ boundedIntegralGeneratorData D, φ ε < m ∧ ∀ ω ∈ boundedIntegralGeneratorData D, queryKey γ *ᵥ ω *ᵥ matrixCentralizer (a.N j) = (ε * ω) *ᵥ matrixCentralizer (a.N j)
def unitEscapeAssembly : Prop := FiniteGrowthAlgebra.JordanSl2Decomposition → boundedUnitGenerators → unitEscapesFunctional
def negativeFourierCoeffsVanish : Prop := ∀ (D : Datum2) (a : D.NilpotentConeData) (j : Fin a.m) k φ (m : ℕ), isIrreducibleDatum D → HasNonscalarAdjointCommutant D → D.IsHolomorphicAtIdentity φ → HasLocalProductExpansion.AutomorphyHypothesis D (D.level2 3) k φ →
  let c := fun (r : ℤ) x => ∫ t in (0 : ℝ)..1, Siegel2.ex (-(r * t)) * φ (NormedSpace.exp (ad D.L ℝ ((6 * t) • frameZeroSet (a.N j))) *ᵥ x) /
    realScaledPeriod D (NormedSpace.exp (ad D.L ℝ ((6 * t) • frameZeroSet (a.N j)))) x ^ k
  (∀ r < -(m : ℤ), ∀ x ∈ D.X, c r x = 0) → ∀ r < 0, ∀ x ∈ D.X, c r x = 0
def fourierVanishingAssembly : Prop := HasPairedFlagTransfer → boundedUnitGenerators → unitEscapesFunctional → negativeFourierCoeffsVanish
def holomorphicQuotientFromFourier : Prop := negativeFourierCoeffsVanish → holomorphicQuotientIsModular
def EmbeddingConjugacy : Prop := ∀ D₀ D ι D' ι' N X N' X', isIrreducibleDatum D₀ → isIrreducibleDatum D → isIrreducibleDatum D' → AdmissibleExtension D₀ D ι N X → AdmissibleExtension D₀ D' ι' N' X' → D.n = D'.n →
  ∃ g, isLieEmbeddingWithBasepoint D D' g ∧ g * realMatrix ι = realMatrix ι' ∧ ∀ ω ∈ boundedIntegralGeneratorData D, ∃ ω' ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D'), g * realSquareMatrix ω = ω' * g
def formDimensionSquareBound : Prop := ∀ D₀, isIrreducibleDatum D₀ → ∀ n, ∃ c : ℕ, ∀ D ι X k j (f : Fin j → Vec2 D.n ℝ → ℂ), isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι X X →
  (∀ i, D.IsAutomorphicForm 3 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ (X + 2) ^ c * (k + 1) ^ (2 * domainComplexDimension D + 1)
def dimensionSquareBoundAssembly : Prop := HasPairedFlagTransfer → ModelDimensionFormula → QuadraticFieldExtensionBound → NumericalBounds → RankStatement → EmbeddingConjugacy → nearbyBoundedFixedPoint → boundedQuotientFamily → IsGenericPair → LocalApproximation → SmallPointGapAndCounting → formDimensionSquareBound
def DenseGenericProjection : Prop := ∀ (D : Datum2) M w r (z : Vec2 D.n ℝ → Fin r → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.IsAutomorphicForm M w (z · i)) →
  (∀ k f, D.IsAutomorphicForm M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) → Dense {A : Matrix (Fin (domainComplexDimension D + 1)) (Fin r) ℂ |
    IsNondegenerate2 D.X (fun x => A *ᵥ z x) ∧ ∀ Γ Y k f, GradingRep D Γ Y → coefficientSpace D Γ 1 (w * k) f → Int D.X Set.univ k f fun x => A *ᵥ z x}
def dimensionBoundFromProjections : Prop := ThetaBaseExistence → finiteCover → DenseGenericProjection → DerivationFromBoundedRelations → formDimensionSquareBound → E.GlobalSections2 → coordinateDependenceTransfer
def QuotientGrowthBound : Prop := ∀ (D : Datum2) M w r (z : Vec2 D.n ℝ → Fin r → ℂ) β J, 0 < M → 3 ∣ M → (∀ i, D.IsAutomorphicForm M w (z · i)) → ExpansionTermIndex D β →
  D.IsAutomorphicForm M (w * (domainComplexDimension D + 1) + 1) (directionalJetDet D β fun x => z x ∘ J) ∧ Control D (w * (domainComplexDimension D + 1) + 1) (directionalJetDet D β fun x => z x ∘ J) ∧
    ∀ C : ℝ, 0 < w → (∀ k f, D.IsAutomorphicForm M (w * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖z y‖ ^ k) → ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X \ orbitSet (D.level2 M) K, C ≤ ‖z y‖ * √(blockMinGram D y ^ w)
def sectionSpanFromJacobian : Prop := finiteCover → DenseGenericProjection → DerivationFromBoundedRelations → holomorphicQuotientIsModular → coordinateDependenceTransfer → QuotientGrowthBound → boundedSectionSpan

end PureShimura2.SubdataAndModularForms
