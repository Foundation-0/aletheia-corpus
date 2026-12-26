/- Reading edition
Combines algebraic extensions, logarithmic derivative expansions, rational row estimates
and local determinant bounds to derive the sharp discriminant pair height bound.
-/

module
public import P.Vojta.R.RationalPlacesVolumeExcessReductionPart2
public import P.Vojta.V.ValuationExtensionAndJacobianBoundsPart2
public import P.Vojta.P.PolynomialRelationsAndTowerHeightsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.Compatibility
open NumberField Module StatementData Filter Matrix Height

def AlgebraicRationalProductEmbedding : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (d : ℕ) (valuationData6 : BoundedUltraproduct U J fun _ => ℚ) (𝔸 : BoundedUltraproduct U J F), Tendsto J U atTop →
    (∀ i, finrank ℚ (F i) = d) → ∃ j : valuationData6.L →+* 𝔸.L, (∀ y, ∀ᶠ i in U, 𝔸.val i (j y) = (valuationData6.val i y : ℚ)) ∧
      ∀ x : 𝔸.L, ∃ g : Polynomial valuationData6.L, g.Monic ∧ g.eval₂ j x = 0

structure DiscriminantBoundCounterexample (P : Pair) (𝒰 : SmallHeight.Frames2 P) (d : ℕ) (ε : ℝ) : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  F : ℕ → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  degree : ∀ i, finrank ℚ (F i) = d
  𝔸 : BoundedUltraproduct U J F
  ι : P.K →+* 𝔸.L
  hEventuallyLt2 : ∀ᶠ i in U, ∃ a b, ε * J i + Real.log |(discr (F i) : ℝ)| <
    placeLogSum (fun β => 𝔸.val i (ι (P.logJacobian2 (𝒰.u β)))) (fun β k => 𝔸.val i (ι (𝒰.u β k))) a b

attribute [instance] DiscriminantBoundCounterexample.field DiscriminantBoundCounterexample.numberField

def NoDiscriminantBoundCounterexample : Prop := ∀ (P : Pair) (𝒰 : SmallHeight.Frames2 P) (d : ℕ), ∀ ε > (0 : ℝ), IsEmpty (DiscriminantBoundCounterexample P 𝒰 d ε)

structure TowerConstants2 (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s : ℕ) where
  κ : IntermediateField ℚ K
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  logDeriv6 : Algebra.IsAlgebraic K K₁
  D : Fin s → Derivation ℚ K₁ K₁
  vertical : ∀ a, ∀ x ∈ κ, D a (algebraMap K K₁ x) = 0
  dual : ∀ a b, D a (algebraMap K K₁ (T b)) = if a = b then 1 else 0

def HasConstrainedLinearCombination {F Φ τ : Type} [Field F] [Fintype Φ] (ℓ : τ → F) (m : Φ → τ → F) (Q : Φ → F → Prop) : Prop :=
  ∃ γ : Φ → F, (∀ a, ℓ a = ∑ φ, γ φ * m φ a) ∧ ∀ φ, Q φ (γ φ)

def LocalCoefficientRepresentationBounds {F Φ τ : Type} [Field F] [NumberField F] [Fintype Φ] (N : ℕ) (x : F) (ℓ : τ → F) (f : Φ → F)
    (m : Φ → τ → F) : Prop :=
  (∀ v : InfinitePlace F, HasConstrainedLinearCombination ℓ m fun _ γ => v γ ≤ N) ∧ ∀ w : FinitePlace F,
    HasConstrainedLinearCombination ℓ m fun φ γ => w (N * γ) ≤ 1 ∧ (w (N : F) = 1 → w x = 1 → w (f φ) = 1 ∨ w γ < 1)

def LogDerivativeExpansion2 : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s : ℕ)
  (𝒯 : TowerConstants2 K K₁ s) (u : Finset K₁), ∃ (Φ : Finset K) (G : Finset K₁) (N : ℕ), 0 < N ∧ (∀ f ∈ Φ, f ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 K₁ F), (∀ g ∈ G, g ∈ z.A) → ∀ x ∈ u,
      LocalCoefficientRepresentationBounds N (z.val x) (fun a => z.val (𝒯.D a x / x)) (fun f : Φ => z.val (algebraMap K K₁ f))
        fun (f : Φ) a => z.val (𝒯.D a (algebraMap K K₁ f) / algebraMap K K₁ f)

def TowerPlaceSumComparison : Prop := ∀ (P : Pair) (𝒰 : SmallHeight.Frames2 P) (K K₁ : Type) [Field K] [CharZero K] [Field K₁]
  [CharZero K₁] [Algebra K K₁] (s : ℕ) (𝒯 : TowerConstants2 K K₁ s) (ι : P.K →+* K₁),
    ∃ (n : ℕ) (B : Type) (_ : Fintype B) (t : Fin n → K₁) (u : B → Fin n → K₁) (A : B → Matrix (Fin n) (Fin n) K₁)
      (S : Finset K) (G : Finset K₁) (N : ℕ), LinearIndependent K₁ (fun k a => 𝒯.D a (t k)) ∧
      (∀ β, (A β).det ≠ 0 ∧ ∀ k, u β k ≠ 0 ∧ ∀ a, 𝒯.D a (u β k) / u β k = ∑ l, 𝒯.D a (t l) * A β l k) ∧
      (∀ c ∈ S, c ∈ 𝒯.κ) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 K₁ F), (∀ g ∈ G, g ∈ z.A) → ∀ a b,
        ∃ a' b', placeLogSum (fun β => z.val (ι (P.logJacobian2 (𝒰.u β)))) (fun β k => z.val (ι (𝒰.u β k))) a b ≤
          placeLogSum (fun β => z.val (A β).det) (fun β k => z.val (u β k)) a' b' +
            finrank ℚ F * (N + ∑ c ∈ S, ht (z.val (algebraMap K K₁ c)))

def RationalRowValuationBounds {Φ τ : Type} (E : Finset Nat.Primes) (Λ : ℝ) (f : Φ → ℚ) (m : Φ → τ → ℚ) : Prop :=
  (∀ φ a, |(m φ a : ℝ)| ≤ Real.exp Λ) ∧ ∀ q : Nat.Primes, ∃ ρ : τ → ℚ, (q ∈ E → ρ = 0) ∧
    (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ φ a, padicNorm q (m φ a - padicValRat q (f φ) * ρ a) ≤ 1

def RationalRowTransformBound : Prop := ∀ (𝒮 : ProductCompatibility) (X : ScaledEmbedding 𝒮) (Φ : Finset X.K) (E : ℕ → Finset Nat.Primes) (η : ℝ),
  (∀ f ∈ Φ, f ≠ 0) → 0 < η → (∀ᶠ i in 𝒮.U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * 𝒮.J i) →
    ∃ e : Matrix (Fin X.s) (Fin X.s) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ᶠ i in 𝒮.U, RationalRowValuationBounds (E i) (2 * η * 𝒮.J i)
      (fun f : Φ => 𝒮.𝔸.val i (X.ι f)) fun (f : Φ) a => 𝒮.𝔸.val i ((e *ᵥ X.logDerivVector X.D f) a)

def FinitePlaceRamificationDiscriminantBounds : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ (q : FinitePlace F → Nat.Primes) (n : FinitePlace F → ℕ),
    (∀ w, 0 < n w ∧ (∀ x : ℚ, w (x : F) = ((padicNorm (q w) x : ℚ) : ℝ) ^ n w) ∧
      Ideal.absNorm w.maximalIdeal.asIdeal ≤ (q w : ℕ) ^ n w ∧
      ∀ x : F, w x < 1 → w x ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ∧
    ∀ S : Finset (FinitePlace F), ∑ w ∈ S, (n w * Real.log (q w : ℕ) -
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ Real.log |(discr F : ℝ)|

def NonarchimedeanDetRankOneUpdateBound : Prop := ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
  (ρ g : Fin n → F) (R : ℝ), IsNonarchimedean w → 1 ≤ R → (∀ a k, w (A a k) ≤ 1) → (∀ a k, w (ρ a * g k) ≤ R) →
    w (A + vecMulVec ρ g).det ≤ R

def HasDeterminantBound : Prop := ∀ n N M : ℕ, 0 < N → ∃ C : ℝ, ∀ (F B Φ : Type) [Field F] [NumberField F] [Fintype B] [Fintype Φ]
  (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ) (m : Φ → Fin n → ℚ)
  (E : Finset Nat.Primes) (Λ : ℝ), Fintype.card Φ ≤ M → c ≠ 0 →
    (∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → RationalRowValuationBounds E Λ f m →
    (∀ β k, LocalCoefficientRepresentationBounds N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    ∀ a b, placeLogSum j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ + C)

def SimpleRootTowerLift : Prop := ∀ (𝒮 : ProductCompatibility) (L : Type) [Field L] [CharZero L] (j : 𝒮.𝔸.L →+* L) (K₀ : Type) [Field K₀]
  [CharZero K₀] (ι : K₀ →+* L), (⊤ : IntermediateField ℚ K₀).FG →
    (∀ x : L, ∃ g : Polynomial 𝒮.𝔸.L, g.Monic ∧ g.eval₂ j x = 0) →
    ∃ (X : ScaledEmbedding 𝒮) (K₁ : Type) (_ : Field K₁) (_ : CharZero K₁) (_ : Algebra X.K K₁) (𝒯 : TowerConstants2 X.K K₁ X.s)
      (ι₀ : K₀ →+* K₁) (ι₁ : K₁ →+* L), 𝒯.κ = X.κ ∧ ι₁.comp ι₀ = ι ∧ ι₁.comp (algebraMap X.K K₁) = j.comp X.ι ∧
      ∀ a f, 𝒯.D a (algebraMap X.K K₁ f) = algebraMap X.K K₁ (X.D a f)

def ProductEmbeddingOfHeightsAndValues : Prop := Assumptions2.DegreeEstimates → Assumptions2.PlaceResidueProperties → AlgebraicRationalProductEmbedding
def ExpansionOfTensorValuationBound : Prop := TensorValuationExtension.UniformLogJacobianRatioBound → LogDerivativeExpansion2
def TowerPlaceSumComparisonReduction : Prop := DualDerivationsExist → LogJacobianBounds.DerivationBasisExtensionality → Assumptions2.FiniteConstantFieldDescent → JacobianContractionBound →
  SmallHeight.numberFieldTransferStatement → TowerPlaceSumComparison
def RationalRowTransformReduction : Prop :=
  Assumptions2.PlaceResidueProperties → LogJacobianBounds.DerivationBasisExtensionality → stages2.RationalExtensionExistence → CoordinateRowTransformBound → RationalRowTransformBound
def TangentMinorPlaceSumAssembly : Prop := FinitePlaceRamificationDiscriminantBounds → NonarchimedeanDetRankOneUpdateBound → HasDeterminantBound
def SimpleRootTowerLiftReduction : Prop := DualDerivationsExist → LogJacobianBounds.DerivationBasisExtensionality → ScaledEmbeddingsExist → SimpleRootTowerLift
def CounterexampleExclusionReduction : Prop := BoundedUltraproductExists → Assumptions2.PlaceResidueProperties → Assumptions2.FiniteSetPointRealization → AlgebraicRationalProductEmbedding → SimpleRootTowerLift →
  TowerPlaceSumComparison → LogDerivativeExpansion2 → RationalRowTransformBound → HasDeterminantBound → NoDiscriminantBoundCounterexample
def ExceptionalSplitStatement : Prop := BoundedUltraproductExists → Assumptions2.PlaceResidueProperties → SmallHeight.GeneratedFieldHeightBound → SmallHeight.HeightProductStatement →
  SmallHeight.PlaceLogJacobianBound → NoDiscriminantBoundCounterexample → ∀ d, LogJacobianHeightBound3 {d} fun C L => L + C

theorem assemble_sharp_discriminant_bound (dual : DualDerivationsExist) (ext : LogJacobianBounds.DerivationBasisExtensionality) (contraction : JacobianContractionBound)
    (toChartAtlas : AdditiveErrorToSharpBound) (hInput42 : BoundedUltraproductExists) (reduction9 : ScaledEmbeddingsExist) (free : CoordinateRowTransformBound)
    (hDegreeEstimates : Assumptions2.DegreeEstimates) (values : Assumptions2.PlaceResidueProperties) (points : Assumptions2.FiniteSetPointRealization)
    (constants : Assumptions2.FiniteConstantFieldDescent) (adjoin : stages2.RationalExtensionExistence) (bound : TensorValuationExtension.UniformLogJacobianRatioBound)
    (compare : SmallHeight.numberFieldTransferStatement) (independence : SmallHeight.GeneratedFieldHeightBound) (coordinate : SmallHeight.HeightProductStatement)
    (le : SmallHeight.PlaceLogJacobianBound) (slot_optional_label_card_le : FinitePlaceRamificationDiscriminantBounds) (rankOne : NonarchimedeanDetRankOneUpdateBound) (logDeriv6 : ProductEmbeddingOfHeightsAndValues)
    (expansion : ExpansionOfTensorValuationBound) (residue2 : TowerPlaceSumComparisonReduction) (pole : RationalRowTransformReduction) (sum : TangentMinorPlaceSumAssembly)
    (expTower : SimpleRootTowerLiftReduction) (contradiction : CounterexampleExclusionReduction) (frames : ExceptionalSplitStatement) : SharpDiscriminantPairHeightBound :=
  toChartAtlas (frames hInput42 values independence coordinate le
    (contradiction hInput42 values points (logDeriv6 hDegreeEstimates values) (expTower dual ext reduction9)
      (residue2 dual ext constants contraction compare) (expansion bound) (pole values ext adjoin free)
      (sum slot_optional_label_card_le rankOne)))

end ArithmeticCore.V.AbcCriteria.Compatibility
