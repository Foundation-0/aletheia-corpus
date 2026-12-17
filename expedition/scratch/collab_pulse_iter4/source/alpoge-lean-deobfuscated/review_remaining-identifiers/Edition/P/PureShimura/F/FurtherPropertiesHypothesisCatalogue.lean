/- Reading edition
Defines hypotheses on theta values, bounded heights, weighted families, Hecke transport
and graded representations that serve as inputs to the bounded height basis statement.
-/

import P.PureShimura.B.BoundedAlgebraicIntegersSiegelLemma
import P.PureShimura.M.ModularFunctionBoundStatements
import P.PureShimura.T.ThetaAlgebraicityStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FurtherProperties
open Matrix Complex MvPolynomial
open W hiding forAllCoordinateEmbeddings hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open SubdataAndModularForms hiding BoundedThetaSetupExists ModularApproximation existsGradedFamily boundedHeightBasis uniformFromCore boundedSubdatumTransfer
open ModularFunctionBounds (QuasiperiodicLift IsNonvanishingForm2)
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 thetaConstantAtLevel periodGraphQuotient toR intToRat IsInfinitesimallySymplectic EventuallyOnPositiveMultiples)

def ThetaQuotientGaloisBound : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ τ ∈ siegelProof g, ∀ N : ℕ, 0 < N → ∃ T : Finset ℂ, T.card ≤ 8 * (M * N) ^ (4 * g + 2) ∧
  ∀ σ : ℂ ≃+* ℂ, (∀ z, z ^ (2 * (M * N) ^ 2) = 1 → σ z = z) → Siegel2.NonzeroScalarProportional (thetaConstantAtLevel M τ) (σ ∘ thetaConstantAtLevel M τ) → ∀ i j,
    σ (thetaConstantAtLevel (M * N) τ i / thetaConstantAtLevel (M * N) τ j) ∈ T
def IntegralBoundedRelation {A κ : Type} [Fintype κ] (X : Set A) (B : ℝ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop := W.IntegralBoundedRelation X B k a b ∧
  ∀ y ∈ X, ∀ (l : ℂ) (β : ℝ), (∀ i, IsBoundedAlgebraic β (l * b y i)) → IsBoundedAlgebraic (B + k * β) (l ^ k * a y)
section
variable {A κ : Type} (X : Set A)
structure Condition (wt : κ → ℕ) (z : A → κ → ℂ) (e Δ Q : ℕ) (B : ℝ) : Prop where
  exists_torsion_mul_eval_ne_zero : ∀ j j' P P', IsWeightedHomogeneous wt P j → IsWeightedHomogeneous wt P' j' → (∀ y ∈ X, eval (z y) (P * P') = 0) →
    (∀ y ∈ X, eval (z y) P = 0) ∨ ∀ y ∈ X, eval (z y) P' = 0
  deg : ∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, IsWeightedHomogeneous wt (P i) j) →
    LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) → n ≤ Δ * (j + 1) ^ e
  periodPoints2 : ∃ S ⊆ X, (∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, IsBoundedAlgebraic B (l ^ wt i * z y i)) ∧ ∀ j ≤ Q, ∀ P, IsWeightedHomogeneous wt P j →
    (∀ y ∈ S, eval (z y) P = 0) → ∀ y ∈ X, eval (z y) P = 0
end
def BoundedSeminormKernelGenerators : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (a : A → ℂ) (b : A → κ → ℂ) (k Δ : ℕ) (B : ℝ),
  0 < k → 0 ≤ B → Condition X (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ ((Δ + k + 2) ^ c) B →
  (∃ I : Fin (e + 1) → κ, IsNondegenerate2 X fun y => b y ∘ I) → Int X Set.univ k a b → ∃ d, d ≠ 0 ∧
    IsBoundedAlgebraic ((Δ + k + Fintype.card κ + B + 2) ^ c) d ∧ IntegralBoundedRelation X ((Δ + k + Fintype.card κ + B + 2) ^ c) k (fun y => d * a y) b
def boundedCoordinateWitness : Prop := ∀ g, Siegel2.EventuallyOnPositiveMultiples fun M => ∃ c : ℕ, ∀ τ ∈ Siegel2.siegelProof g, ∀ (B : ℝ) (N : ℕ), 0 ≤ B → 0 < N → HasBoundedRepresentative B (Siegel2.thetaConstantAtLevel M τ) →
  HasBoundedRepresentative ((B + N + 2) ^ c) (Siegel2.thetaConstantAtLevel (M * N) τ) ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
    HasBoundedRepresentative ((B + N + 2) ^ c) (Sum.elim (fun i => Siegel2.thetaConstantAtLevel M (Siegel2.rationalSymplecticAction α τ) i ^ 2)
      fun i => ((hMem8 α).toBlocks₂₁ * τ + (hMem8 α).toBlocks₂₂).det * Siegel2.thetaConstantAtLevel M τ i ^ 2)
def thetaHeightFromCommutingMatrices : Prop := ∀ g, Siegel2.EventuallyOnPositiveMultiples fun M => ∃ c : ℕ, ∀ τ ∈ Siegel2.siegelProof g, ∀ (N : ℕ) (U : Set (Siegel2.MatrixFamily g ℤ)),
  (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧ Siegel2.hcLe2 τ * A.map Int.cast = A.map Int.cast * Siegel2.hcLe2 τ ∧
    -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ N) →
  Siegel2.hcLe2 τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U) → HasBoundedRepresentative ((N + 2) ^ c) (Siegel2.thetaConstantAtLevel M τ)
def LinearDescentOfTrivialTorsionFiber : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∃ c : ℕ, ∀ τ ∈ siegelProof g, ∀ τ' ∈ siegelProof g, ∀ φ (N : ℕ) (B : ℝ) (Λ : CoordinateFamily g), 0 ≤ B → IsBoundedIsogeny2 N τ τ' φ →
  periodGraphQuotient τ' * hMem8 φ = Λ * periodGraphQuotient τ → HasBoundedRepresentative B (thetaConstantAtLevel M τ) →
    HasBoundedRepresentative ((B + N + 2) ^ c) (Sum.elim (fun i => thetaConstantAtLevel M τ i ^ 2) fun i => Λ.det * thetaConstantAtLevel M τ' i ^ 2)
def ComplexStructureAlgebraicBound : Prop := ∀ m, ∃ c : ℕ, ∀ (Q A : SquareMatrix m ℝ) (U : Set (SquareMatrix m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (Siegel2.intMatrixToReal2 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (Siegel2.intMatrixToReal2 u)ᵀ * Q = -(Q * Siegel2.intMatrixToReal2 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, IsBoundedAlgebraic (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0
section
variable {g : ℕ} (D : Datum2) (τ : Vec2 D.n ℝ → CoordinateFamily g)
def JointCoefficientBound (B₀ : Frame2 D.L D.y₀) (p b : ℕ) (𝒥 : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) (T : ℕ) (B : ℝ) : Prop := HasBoundedRepresentative B (Sum.elim
  (fun S : {S : Matrix (Fin D.n) (Fin (domainComplexDimension D)) ℤ // ∀ j, hPolar D y (frameZeroSet (Sᵀ j)) ≤ T} => 𝒥 y * selectByKeyOrder D B₀ y S ^ p)
  fun S : {S : Matrix (SymplecticIndex g) (Fin g) ℤ // ∀ j, |(fun i => (S i j : ℝ)) ⬝ᵥ (J (Fin g) ℝ * hcLe2 (τ y)) *ᵥ fun i => (S i j : ℝ)| ≤ T} =>
    hOrderAux (τ y) S ^ b)
variable (M p b : ℕ) (𝒥 : Vec2 D.n ℝ → ℂ) (Γ : Subgroup (IntGL D.n)) (B c : ℕ)
def TransformationBound : Prop := ∀ γ ∈ Γ, ∀ T y, SubFamily D T y →
  HasBoundedRepresentative ((B + T + 2) ^ c) (Sum.elim (totalVariationDistance D τ M b 𝒥 (act2 γ y)) (D.idx5 (domainActionMatrix D γ) y ^ p • totalVariationDistance D τ M b 𝒥 y))
def IntegralBasisChange (l : SquareMatrix D.n ℚ) (k : ℕ) : Prop := ∃ m ≤ (B + k + 2) ^ c, ∃ φ : Vec2 D.n ℝ → Fin m → ℂ,
  Span D (IsTrivialOn D (realSquareMatrix l)) (coefficientSpace D Γ l (p * k)) φ ∧ ∀ T y, reindexRat l y = y → SubFamily D T y →
    HasBoundedRepresentative ((B + T + k + 2) ^ c) (Sum.elim (fun i => totalVariationDistance D τ M b 𝒥 y i ^ k) (φ y))
end
def BoxColumnHeightBound : Prop := ∀ p b, UniformInLevel fun c _ D _ l _ τ B => ∀ 𝒥 B₀, IsAdaptedFrame2 D.L D.y₀ D.y₀ B₀ → thetaChar D l τ p b 𝒥 → ∃ s : ℂ, s ≠ 0 ∧
  ∀ T y, reindexRat l y = y → SubFamily D T y → ∀ T' ≥ (B + T + 2) ^ c, JointCoefficientBound D τ B₀ p b (fun x => s * 𝒥 x) y T' ((T' + 2) ^ c)
def denominatorBound : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ) (Δ : ℕ) (B : ℝ), 0 ≤ B →
  Condition X (fun _ => 1) z e Δ ((Δ + 2) ^ c) B → HasSmoothConeCharts X z e → ∃ (δ m : ℕ) (𝒟 : Fin m → MvPolynomial κ ℂ), δ + m ≤ (Δ + 2) ^ c ∧
    (∀ y ∈ X, ∃ j, eval (z y) (𝒟 j) ≠ 0) ∧ ∀ j, (𝒟 j).IsHomogeneous δ ∧ (∀ μ, IsBoundedAlgebraic ((Δ + Fintype.card κ + B + 2) ^ c) ((𝒟 j).coeff μ)) ∧
      ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z → P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) →
        (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ, R.IsHomogeneous (δ + k) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) (𝒟 j) = eval (z y) R
def ThetaSpanInductionStep : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ q p b c₁, 0 < b → choices g M b → forAllGenerators fun c D B _ t => ∀ r τ 𝒥 Γ k,
  ApproximableFamily (g := g) D 1 r τ B q → thetaChar D 1 τ p b 𝒥 → GradingRep D Γ B → TransformationBound D τ M p b 𝒥 Γ B c₁ →
  (∀ i B' l, HasCompatibleGaloisLift D B' (t i) l → IntegralBasisChange D τ M p b 𝒥 Γ (B + B') c₁ l k) → IntegralBasisChange D τ M p b 𝒥 Γ B c 1 k
def uniformDegreeBoundStatement : Prop := ∀ g, Siegel2.EventuallyOnPositiveMultiples fun M => ∀ D₀ n q p b c₁, isIrreducibleDatum D₀ → HasNonscalarAdjointCommutant D₀ → 0 < b → 0 < p → choices g M b → ∃ c : ℕ,
  ∀ D ι r τ B 𝒥 Γ d k, isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι B B → ApproximableFamily (g := g) D 1 r τ B q → thetaChar D 1 τ p b 𝒥 → GradingRep D Γ B → d ≤ B →
    SeparatedByPoints D 1 τ (fun _ => Γ) D.X d → TransformationBound D τ M p b 𝒥 Γ B c₁ → IntegralBasisChange D τ M p b 𝒥 Γ B c 1 k
section
variable (D : Datum2) (y₀ : Vec2 D.n ℝ) (t : Fin 2 → SquareMatrix D.n ℚ) (η : ℝ) (Γ : Subgroup (IntGL D.n)) (B T k : ℕ)
def StructuralData (β : ℝ) (F : QuasiperiodicLift D) : Prop := (∀ l x, (∀ i, HasCompatibleGaloisLift D B (t i) (l i)) → nearTwistedFixedPoint D y₀ t η T l x → HasBoundedRepresentative β fun i => F i (l i) x) ∧
  ∀ i l, HasCompatibleGaloisLift D B (t i) l → ∃ (m : ℕ) (φ : Vec2 D.n ℝ → Fin m → ℂ), m ≤ β ∧ Span D (IsTrivialOn D (realSquareMatrix l)) (coefficientSpace D Γ l k) φ ∧
    ∀ y, reindexRat l y = y → SubFamily D T y → F i l y ≠ 0 ∧ (HasBoundedRepresentative β fun o : Option (Fin m) => o.elim (F i l y) (φ y)) ∧
      ∀ γ ∈ Γ, HasBoundedRepresentative β ![F i (queryKey γ * l * queryKey γ⁻¹) (act2 γ y), D.idx5 (domainActionMatrix D γ) y ^ k * F i l y]
end
def boundedProjectiveInversePolynomials : Prop := ∀ η > 0, forAllGenerators fun c D X y₀ t => ∀ Γ Y B k β F, GradingRep D Γ Y → (X + Y + k + 2) ^ c ≤ B → 0 ≤ β →
  StructuralData D y₀ t η Γ B (B ^ c) k β F → ∃ (r : ℕ) (z : Vec2 D.n ℝ → Fin r → ℂ) (w : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
    Span D D.X (coefficientSpace D Γ 1 k) z ∧ w ≤ (X + Y + k + 2) ^ c ∧ IsNonvanishingForm2 D Γ w v ∧ ∀ l y, HasCompatibleGaloisLift D B (t 0) l → reindexRat l y = y → SubFamily D B y → v y ≠ 0 →
      HasBoundedRepresentative ((B + β + 2) ^ c) fun o : Option (Fin r) => o.elim (F 0 l y) (z y)
def thetaRatioHeightBound : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ n q p b c₁, ∃ c : ℕ, ∀ (D : Datum2) l l' r r' τ τ' B B₀ 𝒥 scale22 γ φ y, D.n ≤ n → isIrreducibleDatum D →
  |(killingMatrix2 D.L ℤ).det| ≤ (B : ℕ) → IsAdaptedFrame2 D.L D.y₀ D.y₀ B₀ → ApproximableFamily (g := g) D l r τ B q → ApproximableFamily D l' r' τ' B q → γ ∈ D.level2 3 → reindexRat l y = y →
  reindexRat l' (act2 γ y) = act2 γ y → SubFamily D B y → IsBoundedIsogeny2 B (τ y) (τ' (act2 γ y)) φ → 𝒥 y ≠ 0 → scale22 (act2 γ y) ≠ 0 → (∀ T ≥ (B + 2) ^ c₁,
    JointCoefficientBound D τ B₀ p b 𝒥 y T ((T + 2) ^ c₁) ∧ JointCoefficientBound D τ' B₀ p b scale22 (act2 γ y) T ((T + 2) ^ c₁)) →
  HasBoundedRepresentative ((B + 2) ^ c) (Sum.elim (totalVariationDistance D τ' M b scale22 (act2 γ y)) (D.idx5 (domainActionMatrix D γ) y ^ p • totalVariationDistance D τ M b 𝒥 y))
def existsGradedFamily : Prop := ForAllLatticeBases CoordStepRel (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∀ M k B T, 0 < M → 3 ∣ M →
  ∃ F, StructuralData D y₀ t τ.2 (D.level2 M) B T (τ.1 * k) ((X + M + k + B + T + 2) ^ c) F
def boundedHeightBasis : Prop := ForAllLatticeBases CoordStepRel (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : Vec2 D.n ℝ → Fin r → ℂ) (w' : ℕ) (v : _), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.IsAutomorphicForm M w) z ∧
    w' ≤ (X + M + w + 2) ^ c ∧ IsNonvanishingForm2 D (D.level2 M) w' v ∧ ∀ l y, HasCompatibleGaloisLift D B (t 0) l → reindexRat l y = y → SubFamily D B y → v y ≠ 0 → z y ≠ 0 →
      HasBoundedRepresentative ((X + M + w + B + 2) ^ c) (z y)

end PureShimura2.FurtherProperties
