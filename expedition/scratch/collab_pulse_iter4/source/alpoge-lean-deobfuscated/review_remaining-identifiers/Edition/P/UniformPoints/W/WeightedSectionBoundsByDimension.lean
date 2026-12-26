/- Reading edition
Defines weighted section spaces and formulates valuation, residue, growth and dimension
induction criteria for bounding the degree needed to realize a transcendence basis.
-/

import P.UniformPoints.G.GaloisDescentOfSectionDegreeBounds
import P.UniformPoints.D.DeterminantControlledRatioFields

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.C
open IntermediateField Set GT Module Submodule Filter
open UniformBounds2 (ForAllFieldExtensions ForAllFinGenExtensions ForAllDerivationBases ForAllBaseChangeEmbeddings ForAllSelfFramedSubmodules ForAllCutOutTuples PrimeDefects TranscendenceBasisWithDualDerivations FinitelyGeneratedExtension HasLogJacobianValuationBound AdaptedHeightBound UniformLevelControl IsDiscreteValuationRingOver IsValuationAdaptedBasis IsValuationUniformizer Box OrderBoundOnPowers satisfiesChartEquations RatiosGenerate FinitenessOverClosure GridBoundary ht growthRate toFamily2 upper_companion)
open UniformPoints2.P (ConductorBoundAfterTwist DerivativeStableCoordinates)
open BoundContext (Over)
open DerivationHeights.Frame2.J (map_log_jacobian_det)
open Fintype (card)
open Coordinates4 (Qbar)
open scoped Classical
section cmFieldPropertiesProof
variable {k K M σ ι κ : Type} [Field k] [Field K] [Field M] [Algebra k K] [Fintype σ] [DecidableEq σ] (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ)
def weightedSections (m : ℕ) : Submodule k K := span k {g | AdaptedHeightBound D μ m (fun _ => 1) g}
def Lw (m : ℕ) : Prop := 0 < m ∧ ∃ (y : σ → K) (g : K), IsTranscendenceBasis k y ∧ g ≠ 0 ∧ ∀ a ∈ insert 1 (range y), g * a ∈ weightedSections D μ m
def hMeasB (w : ℕ) (b : ι → K) (O : ValuationSubring K) : ℕ := max 1 (sInf {r | 0 < r ∧ ∀ i, ConductorBoundAfterTwist D (fun _ => r) O w (b i) 1})
def gradedSectionSpan [Algebra K M] [Algebra k M] (y : M) (c : ℕ) : Submodule k M := span k {f | ∃ a ≤ c, ∃ g ∈ weightedSections D μ a, f = algebraMap K M g * y ^ a}
def DominatesLocalSections (Θ : K) (O : ValuationSubring K) : Prop := IsDiscreteValuationRingOver k O ∧ ∀ g, HasLogJacobianValuationBound D O 1 g 1 → O.valuation g ≤ O.valuation Θ
def hBasis2 (F : Type) [Field F] [Algebra F K] (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) : Prop := ∀ O, IsDiscreteValuationRingOver F O → ∀ j, 1 ≤ O.valuation (f j) →
  ConductorBoundAfterTwist D 0 O m (f j * Θ ^ m) 1 ∧ ((∀ i, b i ∈ O) → HasLogJacobianValuationBound D O m (f j * Θ ^ m) 1)
def hLabel (h : σ → K) : K := map_log_jacobian_det D h / ∏ i, h i
def JacobianNormalizationAlternative (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) (A : Set K) : Prop := range f ⊆ A ∨ ∃ (ε l : K) (h : σ → K) (B : ℕ), map_log_jacobian_det D h ≠ 0 ∧ l ≠ 0 ∧ l ∈ A ∧ (ε = l ∨ ε = 1 ∧ l⁻¹ ∈ range b) ∧
  (∀ i, l ^ B * h i ∈ A ∧ l ^ B / h i ∈ A) ∧ ∀ a ∈ insert 1 (range f), a / (ε * hLabel D h / Θ) ^ m ∈ A
def GeneratingChartFamily (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) {N : ℕ} (x : Fin N → K) : Prop := 1 ∈ range x ∧ adjoin k (range x) = ⊤ ∧ ∃ (q : ℕ) (X : Fin q → K),
  (∀ i, X i ≠ 0 ∧ X i ∈ range x ∧ JacobianNormalizationAlternative D Θ b m f ((· / X i) '' range x)) ∧ ∀ c, ∃ e, toFamily2 k x ^ (c + e) ≤ toFamily2 k (X ^ c) * toFamily2 k x ^ e
structure BigradedExtensionSystem {F : Type} [Field F] [Algebra F K] (Θ : K) (x : ι → K) (Ψ : ℕ → ℕ → Submodule F K) : Prop where
  one : 1 ∈ Ψ 0 0 ∧ 1 ∈ Ψ 1 0 ∧ ∀ i, x i ∈ Ψ 0 1
  mul : ∀ c d c' d', Ψ c d * Ψ c' d' ≤ Ψ (c + c') (d + d')
  ext : ∀ (v : σ → K) (P : MvPolynomial σ k) g n r c c' d, map_log_jacobian_det D v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support, g ^ n ∈ Ψ (n * c) (n * d) →
    g ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ γ i) * hLabel D v / Θ ∈ Ψ c' (r * d) → g * hLabel D v / Θ ∈ Ψ (c + 1) d
def pull (j : K →+* M) (O : ValuationSubring M) : ℕ := if ∀ a, j a ∈ O then 1 else μ (O.comap j)
variable (k)
def GenericMultiplicityOne : Prop := ∃ T : Finset K, ∀ O, IsDiscreteValuationRingOver k O → (∀ t ∈ T, t ∈ O) → μ O = 1
def UniqueAdaptedPlace (A : Finset K) (u : σ → K) (i : σ) (O : ValuationSubring K) : Prop := IsValuationAdaptedBasis k O u i ∧ IsValuationUniformizer O (u i) ∧ DerivativeStableCoordinates k A u ∧ (∀ a ∈ A, a ∈ O) ∧ ∀ O', (∀ a ∈ A, a ∈ O') → IsValuationAdaptedBasis k O' u i → O' = O
end cmFieldPropertiesProof
def forAllGenerators (p : ∀ (k K M σ : Type) [Field k] [Field K] [Field M] [Algebra k K] [Algebra K M] [Algebra k M] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → M →
    (Option σ → Derivation k M M) → Prop) : Prop := PrimeDefects fun k K M _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D (y : M) E, TranscendenceBasisWithDualDerivations (k := k) z D →
  adjoin K {y} = ⊤ → TranscendenceBasisWithDualDerivations (k := k) (Option.elim · y (algebraMap K M ∘ z)) E → p k K M σ D y E
def ForAllResidueCoordinates (k : Type) [Field k] (p : ∀ (L S σ τ : Type) [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (O : ValuationSubring L), (O →+* S) →
    (σ → L) → σ → (σ → Derivation k L L) → (τ → Derivation k S S) → Prop) : Prop := ∀ (L S σ τ : Type) [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] (O : ValuationSubring L) (φ : O →+* S) u i E (ε : {j // j ≠ i} ≃ τ) (w : τ → S) Δ, Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → TranscendenceBasisWithDualDerivations (k := k) u E → IsValuationAdaptedBasis k O u i → IsValuationUniformizer O (u i) → (∀ j, ∃ h, φ ⟨u j.1, h⟩ = w (ε j)) → TranscendenceBasisWithDualDerivations (k := k) w Δ → p L S σ τ O φ u i E Δ
def UniformBasisDegreeBound (v : Prop) (n B : ℕ) : Prop := ForAllDerivationBases fun k K σ _ _ _ _ _ _ D => ∀ [Algebra Qbar k] μ l, FinitelyGeneratedExtension Qbar k → (v → FinitenessOverClosure k K) → card σ = n → (∀ O, 0 < μ O) → GenericMultiplicityOne k μ → Lw D μ l → ∃ m ≤ B, Lw D μ m

def WeightedSectionProperties : Prop := ForAllDerivationBases fun k K _ _ _ _ _ _ _ D => (∀ μ m, (∀ g, g ∈ weightedSections D μ m ↔ AdaptedHeightBound D μ m (fun _ => 1) g) ∧ (GenericMultiplicityOne k μ → (weightedSections D μ m).FG) ∧ ((∀ O, 0 < μ O) → ∀ g ∈ weightedSections D μ m, UniformLevelControl D m g) ∧
    (0 < m → weightedSections D μ m ≠ ⊥ → Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ weightedSections D μ m, ∃ g' ∈ weightedSections D μ m, a = g / g'}) K → Lw D μ m)) ∧
  (∀ (ι : Type) [Finite ι] (b : ι → K), ∀ w > 0, GenericMultiplicityOne k (hMeasB D w b) ∧ ((∀ i, UniformLevelControl D w (b i)) → ∀ i, b i ∈ weightedSections D (hMeasB D w b) w)) ∧
  ∀ (F τ : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] [Fintype τ] [DecidableEq τ] (y : τ → K) D', TranscendenceBasisWithDualDerivations (k := F) y D' →
    ∃ c ≠ (0 : K), ∀ O, IsDiscreteValuationRingOver F O → ∀ m g γ, HasLogJacobianValuationBound D' O m (g * c ^ m) γ ↔ HasLogJacobianValuationBound D O m g γ
def RemoveCompanionHypothesis : Prop := ∀ n B, UniformBasisDegreeBound True n B → UniformBasisDegreeBound False n B
def WeightedSectionTransfer : Prop := ForAllBaseChangeEmbeddings fun k F _ K _ _ _ _ _ _ _ _ j => FinitenessOverClosure k K → GridBoundary F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D', TranscendenceBasisWithDualDerivations (k := k) z D → TranscendenceBasisWithDualDerivations (k := F) (j ∘ z) D' →
  (∀ μ m, GenericMultiplicityOne k μ → weightedSections D' (pull μ j.toRingHom) m = span F (j '' weightedSections D μ m)) ∧ ∀ (ι : Type) [Finite ι] (b : ι → K) μ', ∀ w > 0, (∀ O, 0 < μ' O) → (∀ i, j (b i) ∈ weightedSections D' μ' w) →
    (∀ i, UniformLevelControl D w (b i)) ∧ ∀ m, ∀ g ∈ weightedSections D (hMeasB D w b) m, j g ∈ weightedSections D' μ' m
def GradedSpanValuationDescription : Prop := forAllGenerators fun _ _ M _ _ _ _ _ _ _ _ _ D y E => ∀ μ, ∃ (𝒱 : Set (ValuationSubring M)) (I : ValuationSubring M), (∀ O ∈ insert I 𝒱, DominatesLocalSections E (y ^ 2)⁻¹ O) ∧ IsValuationUniformizer I y⁻¹ ∧
  ∀ c f, f ∈ gradedSectionSpan D μ y c ↔ (∀ O ∈ 𝒱, f ∈ O) ∧ I.valuation f ≤ I.valuation y ^ c
def LiftScaledLocalBounds : Prop := forAllGenerators fun k K M _ _ _ _ _ _ _ _ _ D y E => ∀ w > 0, (∀ g, UniformLevelControl D w g → ∀ O, IsDiscreteValuationRingOver k O → (∃ a, algebraMap K M a ∉ O) → ConductorBoundAfterTwist E (fun _ => w) O w (algebraMap K M g * y ^ w * (y ^ 2)⁻¹ ^ w) 1) ∧
  ∀ (ι κ : Type) [Finite ι] (b : ι → K) (g : κ → K), ∀ m > 0, b ≠ 0 → (∀ i, UniformLevelControl D w (b i)) → (∀ j, g j ∈ weightedSections D (hMeasB D w b) m) →
    hBasis2 E k (y ^ 2)⁻¹ (fun i => algebraMap K M (b i) * y ^ w) m fun j => algebraMap K M (g j) * y ^ m

def ResidueBigradedSystem : Prop := ForAllResidueCoordinates Qbar fun L S _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ (𝒱 : Set (ValuationSubring L)) (I : ValuationSubring L) (Θ y : L) (h : u i * Θ ∈ O) (F ι : Type) [Field F] [Algebra F S]
  [Fintype ι] (x : ι → O), (∀ U ∈ insert I 𝒱, DominatesLocalSections E Θ U) → IsValuationUniformizer I y⁻¹ → φ ⟨u i * Θ, h⟩ ≠ 0 → range (algebraMap F S) ⊆ upper_companion φ {a | ∀ U ∈ insert I 𝒱, a ∈ U} → ∃ Ψ : ℕ → ℕ → Submodule F S,
    BigradedExtensionSystem Δ (φ ⟨_, h⟩) (φ ∘ x) Ψ ∧ ∀ c d, (Ψ c d : Set S) = upper_companion φ {f | (∀ U ∈ 𝒱, U.valuation f ≤ ht (fun i => (x i : L)) U ^ d) ∧ I.valuation f ≤ I.valuation y ^ c * ht (fun i => (x i : L)) I ^ d}
def BigradedPowerContainment : Prop := ForAllCutOutTuples fun F K S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ξ _ D Δ => ∀ N (x : Fin N → K) (Ψ : ℕ → ℕ → Submodule F S) (ι κ : Type) (Θ a : K) (b : ι → K) (f : κ → K) m w lam W,
  BigradedExtensionSystem Δ (algebraMap K S Θ) (algebraMap K S ∘ x) Ψ → Θ ≠ 0 → GeneratingChartFamily D Θ b m f x → (∀ i, algebraMap K S (b i) ∈ Ψ w 0) → satisfiesChartEquations (Ψ (lam * W) 0) (algebraMap K S a) ξ W →
    ∃ d, ∀ J, ∀ g ∈ span F (insert 1 (range f)) ^ (W * J), algebraMap K S (a ^ (m * J) * g) ∈ Ψ ((lam + 1) * m * W * J) d
def LocalChartsOfScaledBounds : Prop := ForAllDerivationBases fun F K _ _ _ _ _ _ _ D => ∀ (ι κ : Type) [Finite ι] [Finite κ] (Θ : K) (b : ι → K) (f : κ → K), ∀ m > 0, Θ ≠ 0 → hBasis2 D F Θ b m f → ∀ O : ValuationSubring K, Over F O → JacobianNormalizationAlternative D Θ b m f O
def GeneratingFamilyOfLocalCharts : Prop := ForAllDerivationBases fun F K _ _ _ _ _ _ _ D => ∀ (ι κ : Type) [Finite κ] (Θ : K) (b : ι → K) (f : κ → K) m, (∀ O : ValuationSubring K, Over F O → JacobianNormalizationAlternative D Θ b m f O) → ∃ (N : ℕ) (x : Fin N → K), GeneratingChartFamily D Θ b m f x
def ForAllAlgClosedComplexEmbeddings (p : ∀ (k K M σ F : Type) [Field k] [Field K] [Field M] [Field F] [Algebra k K] [Algebra K M] [Algebra k M] [Algebra k F] [Algebra F M] [Fintype σ] [DecidableEq σ],
    (σ → Derivation k K K) → (ValuationSubring K → ℕ) → M → (Option σ → Derivation k M M) → Prop) : Prop := forAllGenerators fun k K M σ _ _ _ _ _ _ _ _ D y E => ∀ [Algebra Qbar k] μ l (F : Type) [Field F]
  [Algebra k F] [Algebra F M] [IsScalarTower k F M], FinitelyGeneratedExtension Qbar k → FinitenessOverClosure k K → (∀ O, 0 < μ O) → GenericMultiplicityOne k μ → Lw D μ l → p k K M σ F D μ y E
def GradedSpanGrowth : Prop := forAllGenerators fun k _ M σ _ _ _ _ _ _ _ _ D y _ => ∀ μ l, GenericMultiplicityOne k μ → Lw D μ l → (∀ c c', (gradedSectionSpan D μ y c).FG ∧ gradedSectionSpan D μ y c * gradedSectionSpan D μ y c' ≤ gradedSectionSpan D μ y (c + c')) ∧ ∃ J > 0,
  RatiosGenerate k (gradedSectionSpan D μ y (2 * l * J) : Set M) ∧ ∀ i > 0, l * (i * J) ^ (card σ + 1) ≤ (card σ + 1).factorial * finrank k (gradedSectionSpan D μ y (2 * l * J) ^ i :)
def BoxSectionContainment : Prop := ForAllAlgClosedComplexEmbeddings fun k _ M _ F _ _ _ _ _ _ _ _ _ _ _ D μ y E => ∀ lam, ∀ W > 0, Box k F (gradedSectionSpan D μ y (lam * W) : Set M) (2 * W) →
  (Function.Surjective (algebraMap F M) → Algebra.IsAlgebraic (adjoin k (gradedSectionSpan D μ y (lam + 1) : Set M)) M) ∧ ∀ (ι κ : Type) [Finite ι] [Finite κ] (b : ι → M) (f : κ → M) w, ∀ m > 0,
    (∀ i, b i ∈ gradedSectionSpan D μ y w) → hBasis2 E F (y ^ 2)⁻¹ b m f → ∃ w', ∀ J, ∃ θ ≠ (0 : M), ∀ g ∈ span F (insert 1 (range f)) ^ (W * J), θ * g ∈ span F (gradedSectionSpan D μ y ((lam + 1) * m * W * J + w') : Set M)

def SufficientValuationTests : Prop := ForAllDerivationBases fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Finite ι] (b : ι → K) μ (w : ℕ), GenericMultiplicityOne k μ → (∀ O : ValuationSubring K, if ∀ i, b i ∈ O then 0 < μ O ∧ μ O ≤ w else μ O = 0) → ∃ (N : ℕ) (x : Fin N → K)
  (𝒢 : Set (ValuationSubring K)), (∀ O ∈ 𝒢, ∃ c, isChartPlace k x σ O c) ∧ {O ∈ 𝒢 | μ O = 0}.Finite ∧ ∀ m g, (∀ O ∈ 𝒢, ConductorBoundAfterTwist D μ O m g 1) → g ∈ weightedSections D μ m
def ValuationIsolationAndFiniteness : Prop := ForAllFinGenExtensions fun k K σ _ _ _ _ _ => (∀ O (u : σ → K) i (T : Finset K), IsValuationAdaptedBasis k O u i → IsValuationUniformizer O (u i) → (∀ t ∈ T, t ∈ O) → ∃ A ⊇ T, UniqueAdaptedPlace k A u i O) ∧
  ∀ N (x : Fin N → K), ∀ a ≠ (0 : K), {O : ValuationSubring K | O.valuation a < 1 ∧ ∃ c, isChartPlace k x σ O c}.Finite
def ZeroWeightValuationWitness : Prop := ForAllDerivationBases fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Finite ι] (b : ι → K) μ (w l e : ℕ) (T : ValuationSubring K → Finset K), GenericMultiplicityOne k μ → (∀ O : ValuationSubring K, if ∀ i, b i ∈ O then 0 < μ O ∧ μ O ≤ w else μ O = 0) →
  Lw D μ l → (∃ i, Transcendental k (b i)) → (∀ O, ∀ t ∈ T O, t ∈ O) → ∃ (O : ValuationSubring K) (u : σ → K) (i : σ) (A : Finset K) (m : ℕ) (t : K), 0 < m ∧ μ O = 0 ∧ UniqueAdaptedPlace k A u i O ∧ T O ⊆ A ∧
    (∀ U, IsDiscreteValuationRingOver k U → (∀ a ∈ A, a ∈ U) → U.valuation (u i) = 1 → μ U = 1) ∧ AdaptedHeightBound D μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹ ^ e) t ∧ O.valuation (t * u i ^ m) = O.valuation (map_log_jacobian_det D u) ^ m
def ResidueSectionRestriction : Prop := ∀ (k : Type) [Field k] [CharZero k], ForAllResidueCoordinates k fun L _ _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ (A : Finset L) μ g, ∀ m > 0, UniqueAdaptedPlace k A u i O → GenericMultiplicityOne k μ → (∀ U, IsDiscreteValuationRingOver k U → (∀ a ∈ A, a ∈ U) → U.valuation (u i) = 1 → μ U = 1) →
  AdaptedHeightBound E μ m (fun U => (ht (Subtype.val : A → L) U)⁻¹) g → (∀ U ≠ O, IsDiscreteValuationRingOver k U → ConductorBoundAfterTwist E (fun _ => m) U m g 1 ∧ ((∀ a ∈ A, a ∈ U) → HasLogJacobianValuationBound E U 1 (u i)⁻¹ 1)) ∧ ∃ h, UniformLevelControl Δ m (φ ⟨u i ^ m * g, h⟩)
def residueImage2 {k L S σ : Type} [Field k] [Field L] [Field S] [Algebra k L] [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} (φ : O →+* S) (π : L) (E : σ → Derivation k L L)
    (μ : ValuationSubring L → ℕ) (m : ℕ) : Set S := upper_companion φ ((π ^ m * ·) '' weightedSections E μ m)
def RationalFunctionResidueExtension : Prop := ∀ (L S : Type) [Field L] [Field S] (O : ValuationSubring L) (φ : O →+* S), Function.Surjective φ → IsLocalHom φ → ∃ (O' : ValuationSubring (RatFunc L)) (φ' : O' →+* RatFunc S),
  Function.Surjective φ' ∧ IsLocalHom φ' ∧ O'.comap (algebraMap L (RatFunc L)) = O ∧ (∀ π, IsValuationUniformizer O π → IsValuationUniformizer O' (algebraMap L (RatFunc L) π)) ∧ (∃ h, φ' ⟨RatFunc.X, h⟩ = RatFunc.X) ∧
    ∀ a : O, ∃ h, φ' ⟨algebraMap L (RatFunc L) (a : L), h⟩ = algebraMap S (RatFunc S) (φ a)
def ResiduePowerLifting : Prop := ∀ (k : Type) [Field k] [Algebra Qbar k], ForAllResidueCoordinates k fun _ S _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ μ (ι κ : Type) [Finite ι] [Finite κ] (b : ι → S) (g : κ → S), ∀ w > 0, ∀ m > 0, FinitelyGeneratedExtension Qbar k → μ O = 0 → b ≠ 0 →
  (∀ j, b j ∈ residueImage2 φ (u i) E μ w ∧ UniformLevelControl Δ w (b j)) → RatiosGenerate k (range b) → (∃ c ≠ 0, c ∈ residueImage2 φ (u i) E μ (w + 1)) → (∀ j, g j ∈ weightedSections Δ (hMeasB Δ w b) m) →
    ∃ c ≠ 0, ∃ a, ∀ J, ∀ p ∈ toFamily2 k g ^ J, c * p ∈ residueImage2 φ (u i) E μ (a + m * J)
def BoundedResidueBasisDegree : Prop := ∀ (k : Type) [Field k] [Algebra Qbar k], ForAllResidueCoordinates k fun _ S _ τ _ _ _ _ _ _ _ _ O φ u i E _ => ∀ μ (z : τ → S) (g c : S) a w, ∀ m > 0, FinitelyGeneratedExtension Qbar k → μ O = 0 → (∀ U ≠ O, 0 < μ U) → IsTranscendenceBasis k z → g ≠ 0 → c ≠ 0 →
  (∀ j ≤ 1, ∃ c' ≠ 0, c' ∈ residueImage2 φ (u i) E μ (w + j)) → (∀ J, ∀ p ∈ span k (insert 1 (range z)) ^ J, c * (g ^ J * p) ∈ residueImage2 φ (u i) E μ (a + m * J)) →
    ∃ h ≠ 0, ∀ p ∈ insert 1 (range z), h * p ∈ residueImage2 φ (u i) E μ ((card τ + 3) * m + 1)
def ScaledBasisOfLowerDimensionBound : Prop := ∀ d B, UniformBasisDegreeBound False d B → ForAllDerivationBases fun k K σ _ _ _ _ _ _ D => ∀ [Algebra Qbar k] (Θ : K) (b : Option σ → K), ∀ w > 0, FinitelyGeneratedExtension Qbar k → card σ = d + 1 → Θ ≠ 0 → (∀ o, UniformLevelControl D w (b o * Θ ^ w)) →
  (IsTranscendenceBasis k fun i => b (some i) / b none) → ∃ m > 0, m ≤ (d + 4) * B ∧ ∃ f : σ → K, IsTranscendenceBasis k f ∧ hBasis2 D k Θ b m f

def RelativeScaledBasisBound : Prop := ForAllAlgClosedComplexEmbeddings fun _ _ M σ F _ _ _ _ _ _ _ _ _ _ _ D μ y E => ∀ d B : ℕ, UniformBasisDegreeBound False d B → d < card σ → Algebra.trdeg F M = (d + 1 : ℕ) → ∃ (w q : ℕ) (b : Fin q → M) (f : Fin (d + 1) → M),
  ∃ m > 0, m ≤ (d + 4) * B ∧ (∀ i, b i ∈ gradedSectionSpan D μ y w) ∧ IsTranscendenceBasis F f ∧ hBasis2 E F (y ^ 2)⁻¹ b m f
def IntegralLogDerivativeRelation : Prop := ForAllDerivationBases fun k K σ _ _ _ _ _ ξ D => ∀ J ≠ (0 : K), ∀ i₀, let γ := fun i => ξ i * D i J / J; 2 ≤ Algebra.trdeg (adjoin k (range γ)) K →
  ∃ a ≠ (0 : σ → ℤ), ∃ c : ℤ, a i₀ = 0 ∧ ∑ i, (a i : K) * γ i = c
def ScaledBasisOfAlgebraicSectionSpan : Prop := forAllGenerators fun k _ M σ _ _ _ _ _ _ _ _ D y _ => ∀ μ c, (∀ O, 0 < μ O) → Algebra.IsAlgebraic (adjoin k (gradedSectionSpan D μ y c : Set M)) M → ∃ m ≤ 2 * (1 + (card σ + 1) * c), Lw D μ m
def BoxOfScaledSpanPowers : Prop := ForAllDerivationBases fun k K σ _ _ _ _ _ f _ => ∀ N (V : Set K), ∀ θ ≠ (0 : K), (∀ g ∈ span k (insert 1 (range f)) ^ (card σ * N), θ * g ∈ V) → Box k K V N
def BasisDegreeBoundOfBox : Prop := ForAllAlgClosedComplexEmbeddings fun k _ M σ F _ _ _ _ _ _ _ _ _ _ _ D μ y _ => ∀ d B t w N : ℕ, FinitenessOverClosure F M → Algebra.trdeg F M = d → d ≤ card σ → 0 < B → (∀ d', d = d' + 1 → UniformBasisDegreeBound False d' B) → 0 < w → w ≤ t * N →
  Box k F (gradedSectionSpan D μ y w : Set M) N → ∃ m ≤ 32 * (card σ + 3) ^ 3 * B * t, Lw D μ m
def HomogeneousConeEndomorphism {k K : Type} [Field k] [Field K] [Algebra k K] (U : Submodule k K) (T : ℕ) : Prop := ∀ (E : IntermediateField k K) (q : ℕ), Algebra.trdeg k E = q → ∀ i > 0,
  finrank k (U ^ i :) ≤ (T * i + 1) ^ q * growthRate E ((U ^ i :) : Set K)
def RelativeGrowthOfPowerBounds : Prop := ForAllSelfFramedSubmodules fun _ _ _ _ _ _ τ U => ∀ T, OrderBoundOnPowers τ U T → HomogeneousConeEndomorphism U T
def IntermediateFieldBoxExtraction : Prop := ForAllFieldExtensions fun k K _ _ _ => FinitelyGeneratedExtension k K → FinitenessOverClosure k K → ∀ n : ℕ, Algebra.trdeg k K = n → 0 < n → ∀ U : Submodule k K, U.FG → RatiosGenerate k (U : Set K) → ∃ F : IntermediateField k K, F ≠ ⊥ ∧
  FinitenessOverClosure F K ∧ ∃ j > 0, ∃ T > 0, ∃ j' > 0, ∃ N, HomogeneousConeEndomorphism (U ^ j) T ∧ Box k F ((U ^ (j * j') :) : Set K) N ∧ T * j' ≤ 2 ^ (2 * (n + 2) ^ 2) * N
def DimensionGrowthBound : Prop := ForAllFieldExtensions fun k K _ _ _ => FinitelyGeneratedExtension k K → FinitenessOverClosure k K → ∀ n : ℕ, Algebra.trdeg k K = n → ∀ (U : Submodule k K) (τ : ℕ → ℝ), U.FG → U ≠ ⊥ → RatiosGenerate k (U : Set K) → (∀ d, 0 < τ d) → Antitone τ →
  (∀ (F : IntermediateField k K) (d j N : ℕ), FinitenessOverClosure F K → Algebra.trdeg F K = d → d < n → 0 < j → Box k F ((U ^ j :) : Set K) N → τ d * N ≤ j) →
    ∃ᶠ i : ℕ in atTop, (finrank k (U ^ i :) : ℝ) ≤ ∏ d ∈ Finset.range n, (n * 2 ^ (2 * (n + 2) ^ 2) * i / τ d + 1)
def BasisDegreeInductionStep : Prop := ∀ (n : ℕ) (b : ℕ → ℕ), Monotone b → 0 < b 0 → (∀ d < n, UniformBasisDegreeBound False d (b d)) → UniformBasisDegreeBound True n (2 ^ (4 * (n + 3) ^ 3) * ∏ d ∈ Finset.range n, b d)
def DoubleExponentialBasisBound : Prop := ∀ n, UniformBasisDegreeBound False n (2 ^ 2 ^ (n + 10))
def LargeDegreeSectionGeneration : Prop := ForAllDerivationBases fun k K σ _ _ _ _ _ _ D => ∀ [Algebra Qbar k] μ l, FinitelyGeneratedExtension Qbar k → (∀ O, 0 < μ O) → Lw D μ l → ∀ m ≥ (card σ + 2) * (l + 1) ^ 2, RatiosGenerate k (weightedSections D μ m : Set K)
def ControlledRatiosAtDoubleExponentialLevel : Prop := CertificateWiring.ControlledRatioFieldGeneration
def RatiosGenerateOfControlledGeneration : Prop := CertificateWiring.ControlledRatioFieldGeneration → CertificateWiring.generalTypeRatiosGenerate
def AutomorphismBoundOfControlledGeneration : Prop := UniformBounds2.FiniteGeneralTypeEmbeddings → CertificateWiring.ControlledRatioFieldGeneration → CertificateWiring.automorphismCountBound
end UniformPoints2.C
