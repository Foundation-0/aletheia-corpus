/- Reading edition
Defines the Prop-valued statements of a theta-function height framework. These cover
bounded isogenies between period matrices, theta multiplier and level-raising relations,
period map properties, automorphy factors and box-column height bounds, plus the
implications that combine them.
-/

import P.PureShimura.R.ReductionCellsPeakFormsAndFourierVanishing

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 thetaConstantAtLevel periodGraphQuotient toR intToRat IsInfinitesimallySymplectic EventuallyOnPositiveMultiples)
open MvPolynomial

section
variable {g : ℕ}
def symplecticTrace {R : Type} [CommRing R] (A : MatrixFamily g R) : R := -(J (Fin g) R * Aᵀ * J (Fin g) R * A).trace
def Db {a b : Type} (N : ℕ) (A : Matrix a b ℚ) : Prop := ∃ q, 0 < q ∧ q ≤ N ∧ ∀ i j, (A i j).den ∣ q
def IsBoundedIsogeny2 (N : ℕ) (τ τ' : CoordinateFamily g) (φ : MatrixFamily g ℚ) : Prop := φ.det ≠ 0 ∧ Db N φ ∧ symplecticTrace φ ≤ N ∧ toR φ * hcLe2 τ = hcLe2 τ' * toR φ
variable (D : Datum2) (l : SquareMatrix D.n ℚ) (r : Fin D.n → MatrixFamily g ℚ) (τ : Vec2 D.n ℝ → CoordinateFamily g)
def taggedConsistencyRows (x : Vec2 D.n ℝ) : MatrixFamily g ℝ := ∑ k, x k • toR (r k)
structure ApproximableFamily (B : ℕ) (q : ℚ) : Prop where
  inv : D.EquivariantBasisChanges D l ∧ l * l = 1 ∧ hasBoundedDenominator B l ∧ (∀ k, Db B (r k)) ∧ 0 < q
  lie : ∀ x x', reindexRat l x = x → reindexRat l x' = x' → IsInfinitesimallySymplectic (taggedConsistencyRows D r x) ∧
    taggedConsistencyRows D r x * taggedConsistencyRows D r x' - taggedConsistencyRows D r x' * taggedConsistencyRows D r x = taggedConsistencyRows D r (ad D.L ℝ x *ᵥ x')
  lieCenter : ∃ (ζ : MatrixFamily g ℝ) (Z : Set (MatrixFamily g ℤ)), ζ ∈ Submodule.span ℝ (Siegel2.intMatrixToReal2 '' Z) ∧ (∀ A ∈ Z, symplecticTrace A ≤ B ∧ IsInfinitesimallySymplectic A ∧
    (∀ A' ∈ Z, A * A' = A' * A) ∧ ∀ x, reindexRat l x = x → Siegel2.intMatrixToReal2 A * taggedConsistencyRows D r x = taggedConsistencyRows D r x * Siegel2.intMatrixToReal2 A) ∧
      ∀ y ∈ IsTrivialOn D (realSquareMatrix l), τ y ∈ siegelProof g ∧ hcLe2 (τ y) = (2 : ℝ) • taggedConsistencyRows D r y + ζ
  trace_height_bound : ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ∀ v, reindexRat l v = v → (v ∈ D.pp y → (taggedConsistencyRows D r v ^ 2).trace = q * hPolar D y v) ∧
    (ad D.L ℝ y *ᵥ v = 0 → -(taggedConsistencyRows D r v ^ 2).trace ≤ B * hPolar D y v)
structure thetaChar (p b : ℕ) (𝒥 : Vec2 D.n ℝ → ℂ) : Prop where
  holomorphic : D.IsHolomorphicAtIdentity 𝒥 ∧ ∀ i j, ∃ f, D.IsHolomorphicAtIdentity f ∧ ∀ y ∈ IsTrivialOn D (realSquareMatrix l), τ y i j = f y
  norm2 : ∃ C > 0, ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ‖𝒥 y‖ ^ 2 * blockMinGram D y ^ p = C * ((τ y).map im).det ^ b
  eqv : ∀ γ ∈ D.level2 3, ∀ δ : Siegel2.SubFamily g, Siegel2.CongruentMod 3 δ.1 1 → queryKey γ * l = l * queryKey γ → (∀ y ∈ IsTrivialOn D (realSquareMatrix l), τ (act2 γ y) = Siegel2.act2 δ.1 (τ y)) →
    ∀ y ∈ IsTrivialOn D (realSquareMatrix l), 𝒥 (act2 γ y) * (Siegel2.den δ.1 (τ y)).det ^ b = D.idx5 (domainActionMatrix D γ) y ^ p * 𝒥 y
def selectByKeyOrder (B₀ : Frame2 D.L D.y₀) (y : Vec2 D.n ℝ) (S : Matrix (Fin D.n) (Fin (domainComplexDimension D)) ℤ) : ℂ :=
  Matrix.det ((S.map (Int.cast : ℤ → ℂ))ᵀ * killingMatrix2 D.L ℂ * HasLocalProductExpansion.parameterFiber D B₀ y :)
def hOrderAux (σ : CoordinateFamily g) (S : Matrix (SymplecticIndex g) (Fin g) ℤ) : ℂ := Matrix.det (periodGraphQuotient σ * S.map (Int.cast : ℤ → ℂ) :)
def JointCoefficientBound (B₀ : Frame2 D.L D.y₀) (p b : ℕ) (𝒥 : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) (T : ℕ) (B : ℝ) : Prop := HasBoundedRepresentative B (Sum.elim
  (fun S : {S : Matrix (Fin D.n) (Fin (domainComplexDimension D)) ℤ // ∀ j, hPolar D y (frameZeroSet (Sᵀ j)) ≤ T} => 𝒥 y * selectByKeyOrder D B₀ y S ^ p)
  fun S : {S : Matrix (SymplecticIndex g) (Fin g) ℤ // ∀ j, |(fun i => (S i j : ℝ)) ⬝ᵥ (J (Fin g) ℝ * hcLe2 (τ y)) *ᵥ fun i => (S i j : ℝ)| ≤ T} =>
    hOrderAux (τ y) S ^ b)
def SeparatedByPoints (Γ : ℕ → Subgroup (IntGL D.n)) (A : Set (Vec2 D.n ℝ)) (d : ℕ) : Prop := 0 < d ∧ ∀ N, 0 < N → 3 ∣ N → ∀ x ∈ A, ∀ x' ∈ A,
  ∀ δ : Siegel2.SubFamily g, Siegel2.CongruentMod (d * N) δ.1 1 → τ x' = Siegel2.act2 δ.1 (τ x) → ∃ γ ∈ Γ N, queryKey γ * l = l * queryKey γ ∧ act2 γ '' A = A ∧
    act2 γ x = x' ∧ ∀ y ∈ IsTrivialOn D (realSquareMatrix l), τ (act2 γ y) = Siegel2.act2 δ.1 (τ y)
def totalVariationDistance (M b : ℕ) (𝒥 : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) (i : Siegel2.LayeredIndex g M) : ℂ := 𝒥 y * thetaConstantAtLevel M (τ y) i ^ (2 * b)
end
def choices (g M b : ℕ) : Prop := ∀ (δ : Siegel2.SubFamily g) (s : ℂ), ∀ τ ∈ siegelProof g, δ ∈ Siegel2.diagonal_equalizer_stable g M → thetaConstantAtLevel M (Siegel2.act2 δ.1 τ) = s • thetaConstantAtLevel M τ →
  s ^ (2 * b) = (Siegel2.den δ.1 τ).det ^ b
def UniformInLevel (P : ℕ → ℚ → ∀ (D : Datum2) {g : ℕ}, SquareMatrix D.n ℚ → (Fin D.n → MatrixFamily g ℚ) → (Vec2 D.n ℝ → CoordinateFamily g) → ℕ → Prop) : Prop :=
  ∀ n g q, ∃ c : ℕ, ∀ (D : Datum2) l r τ B, D.n ≤ n → isIrreducibleDatum D → |(killingMatrix2 D.L ℤ).det| ≤ (B : ℕ) → ApproximableFamily (g := g) D l r τ B q → P c q D l r τ B

def FrobeniusChoiceStatement : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => (∃ b > 0, choices g M b) ∧ ∀ δ : Siegel2.SubFamily g, Siegel2.CongruentMod (2 * M ^ 2) δ.1 1 → δ ∈ Siegel2.diagonal_equalizer_stable g M
def ThetaRationalTransformation : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∃ c : ℕ, ∀ N : ℕ, 0 < N → ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
  ∃ (A : Matrix (Siegel2.LayeredIndex g M) (Siegel2.LayeredIndex g (M * N ^ c)) ℂ) (d : ℂ), d ≠ 0 ∧ IsBoundedAlgebraic ((N + 2) ^ c) d ∧ (∀ i j, IsBoundedAlgebraic ((N + 2) ^ c) (A i j)) ∧
    ∀ τ ∈ siegelProof g, ∀ i, d * thetaConstantAtLevel M (Siegel2.rationalSymplecticAction α τ) i ^ 2 =
      ((hMem8 α).toBlocks₂₁ * τ + (hMem8 α).toBlocks₂₂).det * (A *ᵥ thetaConstantAtLevel (M * N ^ c) τ) i ^ 2
def ThetaLevelRaisingSpan : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∃ c : ℕ, ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic ((N + 2) ^ c) d ∧
  ∀ i, IntegralBoundedRelation (siegelProof g) ((N + 2) ^ c) 1 (fun τ => d * thetaConstantAtLevel (M * N) τ i) (thetaConstantAtLevel M)
def BoundedCoordinateWitnessAssembly : Prop := Siegel2.ThetaBaseExistence → ThetaRationalTransformation → ThetaLevelRaisingSpan → boundedCoordinateWitness
def LinearDescentOfTrivialTorsionFiber : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∃ c : ℕ, ∀ τ ∈ siegelProof g, ∀ τ' ∈ siegelProof g, ∀ φ (N : ℕ) (B : ℝ) (Λ : CoordinateFamily g), 0 ≤ B → IsBoundedIsogeny2 N τ τ' φ →
  periodGraphQuotient τ' * hMem8 φ = Λ * periodGraphQuotient τ → HasBoundedRepresentative B (thetaConstantAtLevel M τ) →
    HasBoundedRepresentative ((B + N + 2) ^ c) (Sum.elim (fun i => thetaConstantAtLevel M τ i ^ 2) fun i => Λ.det * thetaConstantAtLevel M τ' i ^ 2)
def LinearDescentAssembly : Prop := boundedCoordinateWitness → polynomialMatrixSquareRoot → LinearDescentOfTrivialTorsionFiber
def AuxiliaryPolynomialExistence4 : Prop := ∀ m, ∃ c : ℕ, ∀ (ψ e : SquareMatrix m ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → hasBoundedDenominator B ψ → hasBoundedDenominator B ψ⁻¹ → hasBoundedDenominator B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (SymplecticIndex g) (Fin m) ℚ) (σ' : Matrix (Fin m) (SymplecticIndex g) ℚ), σ * σ' = 1 ∧ σ' * σ = e ∧
    σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ Db ((B + 2) ^ c) σ ∧ Db ((B + 2) ^ c) σ'
def ComplexStructureAlgebraicBound : Prop := ∀ m, ∃ c : ℕ, ∀ (Q A : SquareMatrix m ℝ) (U : Set (SquareMatrix m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (Siegel2.intMatrixToReal2 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (Siegel2.intMatrixToReal2 u)ᵀ * Q = -(Q * Siegel2.intMatrixToReal2 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, IsBoundedAlgebraic (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0

def PeriodMapProperties : Prop := UniformInLevel fun c _ D g l r τ B => (∀ i j, ∃ f, D.IsHolomorphicAtIdentity f ∧ ∀ y ∈ IsTrivialOn D (realSquareMatrix l), τ y i j = f y) ∧
  Set.InjOn τ (IsTrivialOn D (realSquareMatrix l)) ∧ ∀ y ∈ IsTrivialOn D (realSquareMatrix l), (∀ x ∈ IsTrivialOn D (realSquareMatrix l), ∃ Λ : CoordinateFamily g, Λ.det ≠ 0 ∧
    periodGraphQuotient (τ x) * (1 + ∑ k, D.co y x k • hMem8 (r k)) = Λ * periodGraphQuotient (τ y)) ∧ ∀ Z, IsReduced2 D Z y → (∃ δ : Siegel2.SubFamily g, ∀ i j,
      |hcLe2 (Siegel2.act2 δ.1 (τ y)) i j| ≤ (B + Z + 2) ^ c) ∧ (SubFamily D Z y → ∃ U : Set (MatrixFamily g ℤ), hcLe2 (τ y) ∈ Submodule.span ℝ (Siegel2.intMatrixToReal2 '' U) ∧
        ∀ A ∈ U, IsInfinitesimallySymplectic A ∧ symplecticTrace A ≤ (B + Z + 2) ^ c ∧ ∀ A' ∈ U, A * A' = A' * A)
def PeriodMapPropertiesAssembly : Prop := Siegel2.AdaptedPolynomialBasis → NumericalBounds → boundedBasisAndDisplacement → boundedIntegralKernelStatement → PeriodMapProperties
def jacobianIdentity : Prop := ∀ n g q, ∃ p b : ℕ, 0 < p ∧ 0 < b ∧ ∀ (D : Datum2) l r τ B, D.n ≤ n → isIrreducibleDatum D → ApproximableFamily (g := g) D l r τ B q →
  ∃ 𝒥, D.IsHolomorphicAtIdentity 𝒥 ∧ ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ‖𝒥 y‖ ^ 2 * blockMinGram D y ^ p = ((τ y).map im).det ^ b
def BoxColumnHeightBound : Prop := ∀ p b, UniformInLevel fun c _ D _ l _ τ B => ∀ 𝒥 B₀, IsAdaptedFrame2 D.L D.y₀ D.y₀ B₀ → thetaChar D l τ p b 𝒥 → ∃ s : ℂ, s ≠ 0 ∧
  ∀ T y, reindexRat l y = y → SubFamily D T y → ∀ T' ≥ (B + T + 2) ^ c, JointCoefficientBound D τ B₀ p b (fun x => s * 𝒥 x) y T' ((T' + 2) ^ c)
def BoxColumnHeightAssembly : Prop := NumericalBounds → boundedBasisAndDisplacement → boundedIntegralKernelStatement → nearbyBoundedFixedPoint → fixedPointRationalApprox → ComplexStructureAlgebraicBound → PeriodMapProperties → BoxColumnHeightBound
def CongruenceLiftOfLevel : Prop := UniformInLevel fun c _ D g l _ τ B => l = 1 → ∀ N : ℕ, 0 < N → ∃ Γ, GradingRep D Γ ((B + N + 2) ^ c) ∧ ∀ γ ∈ Γ, ∃ δ : Siegel2.SubFamily g,
  Siegel2.CongruentMod N δ.1 1 ∧ ∀ y ∈ D.X, τ (act2 γ y) = Siegel2.act2 δ.1 (τ y)
def CongruenceLiftAssembly : Prop := NumericalBounds → boundedBasisAndDisplacement → nearbyBoundedFixedPoint → PeriodMapProperties → CongruenceLiftOfLevel
def BoundedPolynomialForIntegrality : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ (D : Datum2) r τ B q p b 𝒥, isIrreducibleDatum D → ApproximableFamily (g := g) D 1 r τ B q → thetaChar D 1 τ p b 𝒥 →
  (∀ N : ℕ, 0 < N → ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous (2 * b) → (fun y => 𝒥 y * eval (thetaConstantAtLevel (M * N) (τ y)) P) ∈ D.polynomialGrowthFunctions) ∧
    ∀ Γ Y k f, GradingRep D Γ Y → coefficientSpace D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖totalVariationDistance D τ M b 𝒥 y‖ ^ k
def MainImplication8 : Prop := Siegel2.ThetaBaseExistence → Siegel2.AdaptedPolynomialBasis → cellCoverExists → cellEigenspaceBounds → BoundTransferStatement → PeriodMapProperties → BoundedPolynomialForIntegrality

def HasSmoothConeCharts {A κ : Type} [Fintype κ] (X : Set A) (z : A → κ → ℂ) (e : ℕ) : Prop := ∀ y ∈ X, ∃ Φ : (Fin (e + 1) → ℂ) → κ → ℂ,
  AnalyticAt ℂ Φ 0 ∧ Φ 0 = z y ∧ z y ≠ 0 ∧ Function.Injective (fderiv ℂ Φ 0) ∧ Filter.map Φ (nhds 0) = nhdsWithin (z y)
    {x | ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ X, eval (z y) P = 0) → eval x P = 0}
def denominatorBound : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ) (Δ : ℕ) (B : ℝ), 0 ≤ B →
  Condition X (fun _ => 1) z e Δ ((Δ + 2) ^ c) B → HasSmoothConeCharts X z e → ∃ (δ m : ℕ) (𝒟 : Fin m → MvPolynomial κ ℂ), δ + m ≤ (Δ + 2) ^ c ∧
    (∀ y ∈ X, ∃ j, eval (z y) (𝒟 j) ≠ 0) ∧ ∀ j, (𝒟 j).IsHomogeneous δ ∧ (∀ μ, IsBoundedAlgebraic ((Δ + Fintype.card κ + B + 2) ^ c) ((𝒟 j).coeff μ)) ∧
      ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z → P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) →
        (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + k) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) (𝒟 j) = eval (z y) R
def BoundedDenominatorAssembly : Prop := siegelKernelSpanBound → BoundedSeminormKernelGenerators → denominatorBound
def HomogeneousQuotientRepresentation : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ (D : Datum2) r τ B q p b 𝒥 Γ Y d, isIrreducibleDatum D → ApproximableFamily (g := g) D 1 r τ B q → thetaChar D 1 τ p b 𝒥 →
  choices g M b → GradingRep D Γ Y → SeparatedByPoints D 1 τ (fun _ => Γ) D.X d → let z := fun y => thetaConstantAtLevel (M * (3 * d)) (τ y)
  HasSmoothConeCharts D.X z (domainComplexDimension D) ∧ ∀ k f, coefficientSpace D Γ 1 (p * k) f → Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧ ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ),
    P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
def ThetaQuotientCriterionAssembly : Prop := Siegel2.ThetaBaseExistence → FrobeniusChoiceStatement → Siegel2.ThetaAlgebraicityFromTorsion → Siegel2.LocalFinitenessAndTranslateLifting → PeriodMapProperties → CongruenceLiftOfLevel → BoundedPolynomialForIntegrality → DenseGenericProjection → HomogeneousQuotientRepresentation
section
variable {g : ℕ} (D : Datum2) (τ : Vec2 D.n ℝ → CoordinateFamily g) (M p b : ℕ) (𝒥 : Vec2 D.n ℝ → ℂ) (Γ : Subgroup (IntGL D.n)) (B c : ℕ)
def TransformationBound : Prop := ∀ γ ∈ Γ, ∀ T y, SubFamily D T y →
  HasBoundedRepresentative ((B + T + 2) ^ c) (Sum.elim (totalVariationDistance D τ M b 𝒥 (act2 γ y)) (D.idx5 (domainActionMatrix D γ) y ^ p • totalVariationDistance D τ M b 𝒥 y))
def IntegralBasisChange (l : SquareMatrix D.n ℚ) (k : ℕ) : Prop := ∃ m ≤ (B + k + 2) ^ c, ∃ φ : Vec2 D.n ℝ → Fin m → ℂ,
  Span D (IsTrivialOn D (realSquareMatrix l)) (coefficientSpace D Γ l (p * k)) φ ∧ ∀ T y, reindexRat l y = y → SubFamily D T y →
    HasBoundedRepresentative ((B + T + k + 2) ^ c) (Sum.elim (fun i => totalVariationDistance D τ M b 𝒥 y i ^ k) (φ y))
end
def existsAdmissibleThetaChoice : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ D₀ n q p b c₁, isIrreducibleDatum D₀ → HasNonscalarAdjointCommutant D₀ → 0 < b → choices g M b → ∃ c : ℕ, ∀ D ι r τ B 𝒥 Γ d k,
  isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι B B → ApproximableFamily (g := g) D 1 r τ B q → thetaChar D 1 τ p b 𝒥 → GradingRep D Γ B → d ≤ B →
  SeparatedByPoints D 1 τ (fun _ => Γ) D.X d → TransformationBound D τ M p b 𝒥 Γ B c₁ → IntegralBasisChange D τ M p b 𝒥 Γ B c 1 k
def ThetaSpanAssembly : Prop := Siegel2.ThetaBaseExistence → FrobeniusChoiceStatement → boundedCoordinateWitness → thetaHeightFromCommutingMatrices → PeriodMapProperties → CongruenceLiftOfLevel → BoundedPolynomialForIntegrality → HomogeneousQuotientRepresentation → denominatorBound → coordinateDependenceTransfer → holomorphicQuotientIsModular → vanishingAtSmallPointsCriterion → siegelKernelSpanBound → existsAdmissibleThetaChoice
def ThetaSpanInductionStep : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ q p b c₁, 0 < b → choices g M b → forAllGenerators fun c D B _ t => ∀ r τ 𝒥 Γ k,
  ApproximableFamily (g := g) D 1 r τ B q → thetaChar D 1 τ p b 𝒥 → GradingRep D Γ B → TransformationBound D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, HasCompatibleGaloisLift D B' (t i) l → IntegralBasisChange D τ M p b 𝒥 Γ (B + B') c₁ l k) → IntegralBasisChange D τ M p b 𝒥 Γ B c 1 k

end PureShimura2.SubdataAndModularForms
