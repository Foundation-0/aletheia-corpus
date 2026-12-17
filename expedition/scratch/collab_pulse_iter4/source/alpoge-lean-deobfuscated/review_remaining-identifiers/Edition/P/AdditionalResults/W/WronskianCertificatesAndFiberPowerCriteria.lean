/- Reading edition
Defines Wronskian-style minors, certified families and determinant products over fiber
powers, then states bounded-growth criteria, valuation extension facts and assembly
implications showing general type passes through towers and special fibers.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType

set_option autoImplicit false
noncomputable section
namespace UniformBounds2
open IntermediateField GT BoundContext DerivationHeights.Frame2.J Submodule Set
open Coordinates4 (Qbar)
section cmFieldPropertiesProof
variable {k Ω R L κ τ ι I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
def wronskian9 (D : κ → R → R) (f : Option κ → R) : R := (Matrix.of fun a b : Option κ => a.elim (f b) fun a => D a (f b)).det
variable (Ω) in
def toFamily2 (x : ι → R) : Submodule Ω R := span Ω (range x)
variable (Ω) in
def HasUniformBound (D : κ → R → R) (x : ι → R) : Submodule Ω R := toFamily2 Ω fun J : Option κ → ι => wronskian9 D (x ∘ J)
variable (Ω) in
structure UniformBoundCertificate (y : κ → R) (D : κ → R → R) (x : ι → R) (θ : R) (e N : ℕ) : Prop where
  mem : insert 1 (range y) ⊆ range x
  top : adjoin Ω (range x) = ⊤
  ne : θ ≠ 0
  pos : 0 < e
  cert : span Ω {θ} * toFamily2 Ω x ^ (N + e * (Fintype.card κ + 1) + 1) ≤ HasUniformBound Ω D x ^ e * toFamily2 Ω x ^ N
variable (Ω) in
def SubFamily (D : κ → R → R) (x : ι → R) (θ : R) (a w : ℕ) : Submodule Ω R := span Ω {θ ^ a} * HasUniformBound Ω D x ^ w * toFamily2 Ω x ^ (a - w * (Fintype.card κ + 1))
def ImportedChain (δ : τ → R → R) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) (ρ : ℕ) : Prop :=
  ∀ i < ρ, ∀ v ∈ V, ∀ η ∈ K i, v * η ∈ K (i + 1) ∧ ∀ a, δ a v * η ∈ K (i + 1) ∧ v * δ a η ∈ K (i + 1)
variable [Algebra Ω L] [Fintype I] [DecidableEq I]
def Z (t : τ → Ω) (y : κ → R) (ι : I → R →ₐ[Ω] L) : τ ⊕ I × κ → L := Sum.elim (algebraMap Ω L ∘ t) fun p => ι p.1 (y p.2)
variable (k) in
def Good [Algebra k L] (t : τ → Ω) (y : κ → R) (ι : I → R →ₐ[Ω] L) (m c : ℕ) {l : ℕ} (b : Fin l → Ω) (g : L) : Prop :=
  ∀ D, TranscendenceBasisWithDualDerivations (k := k) (Z t y ι) D → TaggedIndex D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) g
variable {r : ℕ} (ψ : Fin r → R) {Λ : Type} [Fintype Λ] (j : Λ × Fin r → R →ₐ[Ω] L)
def commutator3 : L := ∏ l, (Matrix.of fun a b => j (l, a) (ψ b)).det
variable (k) in
def Φ [Algebra k L] : IntermediateField k L := adjoin k (range fun π : Equiv.Perm (Λ × Fin r) => commutator3 ψ (j ∘ π) / commutator3 ψ j)
variable (Ω) in
def RatioGeneratingBasis : Prop := 0 < r ∧ LinearIndependent Ω ψ ∧ adjoin Ω {a | ∃ i i', a = ψ i / ψ i'} = ⊤
end cmFieldPropertiesProof
def ForAllTranscendenceBases (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D, FinitelyGeneratedExtension k Ω → IsTranscendenceBasis k t → TranscendenceBasisWithDualDerivations y D → FinitenessOverClosure Ω R → GeneralType2 Ω R → p Ω R τ κ t y D
def ForAllIndependentEmbeddings (k Ω R I : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Fintype I]
    (p : ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L], (I → R →ₐ[Ω] L) → Prop) : Prop :=
  ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] ι, IsIndependentCompositum ι → p L ι
def ForAllCharZeroFields (p : ∀ (k : Type) [Field k], Prop) : Prop := ∀ (k : Type) [Field k] [CharZero k], p k

def GeneralTypeHasCertificate : Prop := ForAllDerivationBases fun Ω R _ _ _ _ _ _ y D => GeneralType2 Ω R → ∃ (M : ℕ) (x : Fin M → R) (θ : R) (e N : ℕ), UniformBoundCertificate Ω y (D ·) x θ e N
def CertificateBoundsSubFamily : Prop := ForAllDerivationBases fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N, UniformBoundCertificate Ω y (D ·) x θ e N → GeneralType2 Ω R ∧
  ∀ a w, w * (Fintype.card κ + 1) ≤ a → ∀ g ∈ SubFamily Ω (D ·) x θ a w, TaggedIndex D (e * a + w) (fun _ => 1) g
def GeneralTypeDescentReduction2 : Prop := GeneralTypeHasCertificate → CertificateBoundsSubFamily → DualDerivationsAndJacobianChange → boundedCommonFieldExtension → GeneralTypeOfHeightBounds → generalTypePureTranscendentalDescent → GeneralTypeDescends
def SubFamilyProductsHaveGrowth : Prop := ForAllCharZeroFields fun k _ => ForAllTranscendenceBases k fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ M (x : Fin M → R) θ e N, UniformBoundCertificate Ω y (D ·) x θ e N → ∀ a w, w * (Fintype.card κ + 1) ≤ a →
  ∀ U ≤ SubFamily Ω (D ·) x θ a w, ∃ (l : ℕ) (b : Fin l → Ω) (n : ℕ) (g : Fin n → R), toFamily2 Ω g = U ∧ range t ⊆ range b ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, ForAllIndependentEmbeddings k Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, Good k t y ι (e * a + w) c b (∏ i, ι i (g (J i)))
def TaggedSpanBound : Prop := ForAllDerivationBases fun Ω R _ _ _ _ _ _ y D => ∀ (ι : Type) [Fintype ι] (x : ι → R), ∃ δ ≠ 0, ∃ (c n : ℕ) (μ : Fin n → R), ∀ m a g,
  TaggedIndex D m (fun O => ht x O ^ a) g → δ ^ (m + a + 1) * g ∈ span Ω (insert 1 (range y)) ^ (c * (m + a + 1)) * toFamily2 Ω μ
def DimensionGrowthBound : Prop := ForAllDerivationBases fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N, UniformBoundCertificate Ω y (D ·) x θ e N → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (V : Submodule Ω R) m ρ,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → V.FG → 0 < m → ∃ (l : ℕ) (K : ℕ → Submodule Ω R), ρ * (Fintype.card κ + 1) ≤ l ∧ ImportedChain (δ ·) V K ρ ∧
    (∀ i ≤ ρ, K i ≤ SubFamily Ω (D ·) x θ (m * l) (i * m)) ∧ ∃ d ∈ toFamily2 Ω x ^ (m * l), d ≠ 0 ∧ θ ^ (m * l) * d ∈ K 0
def HomogeneousCompletionOfMinor : Prop := ForAllDerivationBases fun Ω R κ _ _ _ _ _ _ D => ∀ M (x : Fin M → R) l (J : Option κ → Fin M), wronskian9 (D ·) (x ∘ J) ≠ 0 → ∀ d ∈ toFamily2 Ω x ^ l, d ≠ 0 →
  ∃ l', ∃ d' ∈ toFamily2 Ω x ^ l', ∃ P ≠ (0 : MvPolynomial (Option κ) Ω), P.IsHomogeneous (l + l') ∧ d * d' = MvPolynomial.aeval (x ∘ J) P

def ExistsGrowthProductSection : Prop := ForAllTranscendenceBases Qbar fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), RatioGeneratingBasis Ω ψ ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), ForAllIndependentEmbeddings Qbar Ω R (Λ × Fin r) fun _ _ _ _ _ ι => Good Qbar t y ι m c b (g • commutator3 ψ ι)
def ExistsGrowthSections (k : Type) [Field k] : Prop := ForAllTranscendenceBases k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), (∀ i, TaggedIndex D m (fun _ => 1) (ψ i)) ∧
  ∀ n, ForAllIndependentEmbeddings k Ω R (Fin n) fun _ _ _ _ _ ι => ∃ a : (Fin n → Fin r) → Ω, Good k t y ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) ∧ ∑ J, a J • ∏ i, ψ (J i) ≠ 0
def FieldExtensionTransfer : Prop := ∀ (Ω L S τ κ : Type) [Field Ω] [Field L] [Field S] [Algebra Qbar Ω] [Algebra Ω L] [Algebra Qbar L] [IsScalarTower Qbar Ω L] [Algebra Qbar S]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S), FinitelyGeneratedExtension Qbar L →
  IsTranscendenceBasis Qbar t → IsValuationAdaptedBasis Qbar O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : Qbar, ∃ h, φ ⟨algebraMap Qbar L c, h⟩ = algebraMap Qbar S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) →
  GeneralType2 (adjoin Qbar (range s)) S → GeneralType2 Ω L

def JacobianOrPowerRatioBasis : Prop := ForAllDerivationBases fun k L σ _ _ _ _ _ z D => ∀ (O : ValuationSubring L) i π D', IsValuationAdaptedBasis k O z i → IsValuationUniformizer O π → TranscendenceBasisWithDualDerivations (k := k) (Function.update z i π) D' →
  (∃ e : ℕ, 0 < e ∧ O.valuation (map_log_jacobian_det D' z * π / z i - e) < 1) ∧ ∀ (S : Type) [Field S] [Algebra k S] (φ : O →+* S) (w : {j // j ≠ i} → S) Δ, IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨z j.1, h⟩ = w j) → TranscendenceBasisWithDualDerivations (k := k) w Δ → ∀ j (f : O), ∃ h, φ ⟨D j.1 f, h⟩ = Δ j (φ f)
def QBarCriterionTransfers : Prop := ExistsGrowthSections Qbar → ∀ (F : Type) [Field F] [Algebra Qbar F], FinitelyGeneratedExtension Qbar F → ExistsGrowthSections F
def ValuationExtensionToProducts : Prop := ForAllCharZeroFields fun k _ => ForAllTranscendenceBases k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ (O : ValuationSubring R) i₀, IsValuationAdaptedBasis k O (Sum.elim (algebraMap Ω R ∘ t) y) (.inl i₀) →
  ∀ n, ForAllIndependentEmbeddings k Ω R (Fin (n + 1)) fun L _ _ _ _ ι => let T := {O' : ValuationSubring L | IsValuationAdaptedBasis k O' (Z t y ι) (.inl i₀) ∧ ∀ i, O'.comap (ι i : R →+* L) = O}
    (∀ (A : Type) [Fintype A] (f : A → Fin (n + 1) → R), (∀ O' ∈ T, ∑ a, ∏ i, ι i (f a i) ∈ O') → ∑ a, ∏ i, f a i ∈ O) ∧
    (IsValuationUniformizer O (algebraMap Ω R (t i₀)) → ∀ O' ∈ T, ∀ D, TranscendenceBasisWithDualDerivations (k := k) (Z t y ι) D → ∀ a, PreservesValuationRingOn (D a) O' univ)
def GeneralTypeTransitivityFromCriterion : Prop := ForAllCharZeroFields fun k _ => ExistsGrowthSections k → ForAllTranscendenceBases k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => GeneralType2 k Ω → GeneralType2 k R
def GeneralTypeTowerAssembly : Prop := DualDerivationsAndJacobianChange → GeneralTypeStableUnderBaseChange → GeneralTypeDescends → (∀ (F : Type) [Field F] [Algebra Qbar F], FinitelyGeneratedExtension Qbar F → ExistsGrowthSections F) → GeneralTypeTransitivityFromCriterion → GeneralTypeTower
def forAllGenerators (p : ∀ (k Ω R : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] (r : ℕ), (Fin r → R) → Prop) : Prop :=
  PrimeDefects fun k Ω R _ _ _ _ _ _ => FinitelyGeneratedExtension Ω R → FinitenessOverClosure Ω R → ∀ r ψ, RatioGeneratingBasis Ω ψ → p k Ω R r ψ
def ProductEmbeddingStructure : Prop := forAllGenerators fun k Ω R _ _ _ _ _ r ψ => ∀ (Λ : Type) [Fintype Λ], ForAllIndependentEmbeddings k Ω R (Λ × Fin r) fun L _ _ _ _ ι => commutator3 ψ ι ≠ 0 ∧
  (∀ (Λ' : Type) [Fintype Λ'] (e : Λ' × Fin r ↪ Λ × Fin r), Φ k ψ (ι ∘ e) ≤ Φ k ψ ι) ∧ (4 ≤ Fintype.card Λ → ∀ e : Option (Fin r) ↪ Λ × Fin r,
    ∃ A : Matrix (Fin r) (Fin r) L, A.det ≠ 0 ∧ (∀ a b, A a b ∈ ⨆ i, (ι (e i)).fieldRange) ∧ ∀ z, ∃ (c : L) (ν : Fin r → L), (∀ a, ν a ∈ Φ k ψ ι) ∧ ι z ∘ ψ = c • A.mulVec ν)
def EventuallyAlgebraicOverImage : Prop := forAllGenerators fun k Ω R _ _ _ _ _ r ψ => GeneralType2 Ω R → ∃ s₀, ∀ s ≥ s₀, ForAllIndependentEmbeddings k Ω R (Fin s × Fin r) fun L _ _ _ _ ι =>
  Algebra.IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) L
def FiberPowerGeneralTypeSubfield : Prop := ForAllTranscendenceBases Qbar fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ∃ n > 0, ForAllIndependentEmbeddings Qbar Ω R (Fin n) fun L _ _ _ _ _ =>
  ∃ W : IntermediateField Qbar L, GeneralType2 Qbar W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def LieEnvelopeDimensionCondition : Prop := DualDerivationsAndJacobianChange → localJacobianBoundProperties → BoundedSeminormKernelGenerators → GenericCompositumExists → GeneralTypeOfHeightBounds → generalTypePureTranscendentalDescent → ProductEmbeddingStructure → EventuallyAlgebraicOverImage → ExistsGrowthProductSection → FiberPowerGeneralTypeSubfield
def MainReductionChain : Prop := DualDerivationsAndJacobianChange → GeneralTypeStableUnderBaseChange → GeneralTypeDescends → BaseChangeProperties2 → GenericCompositumExists → HolomorphicCoordinateHeightComparison → GeneralTypeSubfieldsBoundedByDescent → FiberPowerGeneralTypeSubfield → HighFiberPowerGeneralType
def SpecialFiberAssembly : Prop := adaptedBasisProperties → GeneralTypeStableUnderBaseChange → GeneralTypeDescends → FieldExtensionTransfer → GeneralTypeFromSpecialFiber

def GeneralTypeWithPointsAlgebraic : Prop := ∀ (W : Type) [Field W] [CharZero W], GeneralType2 ℚ W → HasPointsOnFGSubalgebras ℚ W → Algebra.IsAlgebraic ℚ W
def ChartFieldsNoGeneralTypeSubfields : Prop := ForAllFieldExtensions fun Ω R _ _ _ => ∀ [CharZero Ω], HasPointsOnFGSubalgebras ℚ Ω → HasPointsOnFGSubalgebras Ω R → FinitenessOverClosure Ω R ∧ ∀ C : IntermediateField Ω R, GeneralType2 Ω C → C = ⊥
def GeneralTypeSpreadsOut : Prop := ∀ (L ι ν μ : Type) [Field L] [Algebra Qbar L] [Fintype ι] [Fintype ν] [Fintype μ] (c : ι → L) (ξ : ν → L) (e : μ → ν), ∃ s ∉ defectIdeal Qbar c,
  ∀ (c' : ι → Qbar) (L' : Type) [Field L'] [Algebra Qbar L'] (compositeMap : ν → L'), s ∉ defectIdeal Qbar c' → defectIdeal Qbar (Sum.elim c ξ) ≤ defectIdeal Qbar (Sum.elim (algebraMap _ L' ∘ c') compositeMap) →
    (∀ x : ν → Qbar, defectIdeal Qbar (Sum.elim c ξ) ≤ defectIdeal Qbar (Sum.elim c' x) → defectIdeal Qbar compositeMap ≤ defectIdeal Qbar x) → GeneralType2 Qbar (adjoin Qbar (range (compositeMap ∘ e))) →
    GeneralType2 (adjoin Qbar (range c)) (adjoin (adjoin Qbar (range c)) (range (ξ ∘ e)))
def UniformityAssembly : Prop := GeneralTypeStableUnderBaseChange → GeneralTypeSubfieldsBoundedByDescent → ChartFieldsNoGeneralTypeSubfields → GeneralTypeSpreadsOut → Uniform3
def BoundedIrreducibleDecomposition2 : Prop := ∀ N δ, ∃ B : ℕ, ∀ X : Set (Fin N → Qbar), CutOutInWeight2 δ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, Coordinates4.Irred2 X Z ∧ CutOutInWeight2 B Z
def PeriodRepresentationOfChartBounds : Prop := BoundedIrreducibleDecomposition2 → Uniform3 → PeriodRepresentation
def QbarPointCountOfUniformCover : Prop := PeriodRepresentation → Count2
def DiscriminantHeightAssembly : Prop := GT.HyperellipticGeneralTypeCriterion → GeneralTypeStableUnderBaseChange → Count2 → UniformHyperellipticPointBound
end UniformBounds2
