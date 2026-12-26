/- Reading edition
Defines valuation conditions on transcendence bases and Jacobian determinants and
formulates general type criteria, extension and descent statements, and rigidity
properties for derivations.
-/

import P.AdditionalResults.G.GeneralTypeAndUniformPointBounds
import P.AdditionalResults.P.PolarizedDynamicalSystemDefinitions
import P.AdditionalResults.J.JacobianValuationControl

set_option autoImplicit false
noncomputable section
namespace UniformBounds2
open IntermediateField GT BoundContext DerivationHeights.Frame2.J Submodule Set
section cmFieldPropertiesProof
variable {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ]
structure TranscendenceBasisWithDualDerivations (z : σ → K) (D : σ → Derivation k K K) : Prop where
  fg : (⊤ : IntermediateField k K).FG
  tb : IsTranscendenceBasis k z
  dual : ∀ a b, D a (z b) = if a = b then 1 else 0
def HasLogJacobianValuationBound (D : σ → Derivation k K K) (O : ValuationSubring K) (m : ℕ) (g : K) (γ : O.ValueGroup) : Prop :=
  ∃ u : σ → K, (∀ i, u i ∈ O) ∧ O.valuation g ≤ γ * O.valuation (map_log_jacobian_det D u) ^ m
variable (k) in
def IsDiscreteValuationRingOver (O : ValuationSubring K) : Prop := IsDiscreteValuationRing O ∧ Over k O
def TaggedIndex (D : σ → Derivation k K K) (m : ℕ) (w : ∀ O : ValuationSubring K, O.ValueGroup) (g : K) : Prop := ∀ O, IsDiscreteValuationRingOver k O → HasLogJacobianValuationBound D O m g (w O)
def ht [Fintype ι] (b : ι → K) (O : ValuationSubring K) : O.ValueGroup := max 1 (maxValuation2 O b)
variable (k) in
def IsValuationAdaptedBasis (O : ValuationSubring K) (u : σ → K) (i : σ) : Prop := IsTranscendenceBasis k u ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (MvPolynomial.aeval u P) = 1
def IsValuationUniformizer (O : ValuationSubring K) (π : K) : Prop := π ≠ 0 ∧ O.valuation π < 1 ∧ ∀ a, O.valuation a < 1 → O.valuation a ≤ O.valuation π
def PreservesValuationRingOn (δ : K → K) (O : ValuationSubring K) (S : Set K) : Prop := ∀ a ∈ S, a ∈ O → δ a ∈ O
def IsEtaleGenerator (O : ValuationSubring K) (θ : K) (χ : Polynomial k) : Prop := χ.Monic ∧ Polynomial.aeval θ χ = 0 ∧
  (∀ n, algebraMap k K (χ.coeff n) ∈ O) ∧ O.valuation (Polynomial.aeval θ χ.derivative) = 1
variable (k K) in
def HasPointsOnFGSubalgebras : Prop := ∀ S : Finset K, Nonempty (Algebra.adjoin k (S : Set K) →ₐ[k] k)
def GridBoundary (F : Type) {L : Type} [Field F] [Field L] [Algebra F L] [Algebra k L] (j : K →ₐ[k] L) : Prop :=
  adjoin F (range j) = ⊤ ∧ Algebra.trdeg F L = Algebra.trdeg k K
end cmFieldPropertiesProof
abbrev FinitelyGeneratedExtension (k K : Type) [Field k] [Field K] [Algebra k K] : Prop := (⊤ : IntermediateField k K).FG
def ForAllFieldExtensions (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], p k K
def ForAllFinGenExtensions (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], Prop) : Prop :=
  ForAllFieldExtensions fun k K _ _ _ => FinitelyGeneratedExtension k K → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], p k K σ
def ForAllDerivationBases (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → K) → (σ → Derivation k K K) → Prop) : Prop :=
  ForAllFinGenExtensions fun k K σ _ _ _ _ _ => ∀ z D, TranscendenceBasisWithDualDerivations z D → p k K σ z D
def ForAllBaseChangeEmbeddings (p : ∀ (k F L K : Type) [Field k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [Algebra k K], (K →ₐ[k] L) → Prop) : Prop :=
  PrimeDefects fun k F L _ _ _ _ _ _ => ∀ (K : Type) [Field K] [Algebra k K] j, p k F L K j

def DualDerivationsAndJacobianChange : Prop := ForAllFinGenExtensions fun k K σ _ _ _ _ _ => ∀ z : σ → K, IsTranscendenceBasis k z → (∃! D, TranscendenceBasisWithDualDerivations (k := k) z D) ∧
  ∀ z' D, TranscendenceBasisWithDualDerivations (k := k) z' D → map_log_jacobian_det D z ≠ 0 ∧ ∀ D', TranscendenceBasisWithDualDerivations (k := k) z D' → ∀ u, map_log_jacobian_det D u = map_log_jacobian_det D z * map_log_jacobian_det D' u
def adaptedBasisProperties : Prop := ForAllFinGenExtensions fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i, IsValuationAdaptedBasis k O u i → IsDiscreteValuationRingOver k O ∧ (∀ j, u j ∈ O) ∧ (∃ π, IsValuationUniformizer O π) ∧ (∀ π, IsValuationUniformizer O π → IsValuationAdaptedBasis k O (Function.update u i π) i) ∧
  (∀ D, TranscendenceBasisWithDualDerivations (k := k) u D → ∀ z : σ → K, O.valuation (map_log_jacobian_det D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (map_log_jacobian_det D z * u i) < 1)) ∧
  ∀ (S : Type) [Field S] [Algebra k S] (φ : O →+* S) (w : {j // j ≠ i} → S), Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k K c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨u j.1, h⟩ = w j) → FinitelyGeneratedExtension k S ∧ IsTranscendenceBasis k w
def jacobianBoundOrAdaptedBasis : Prop := ForAllDerivationBases fun k K σ _ _ _ _ _ _ D => ∀ O, IsDiscreteValuationRingOver k O → (∀ a, HasLogJacobianValuationBound D O 1 a 1) ∨ ∃ (u : σ → K) (i : σ), IsValuationAdaptedBasis k O u i ∧ IsValuationUniformizer O (u i)
def derivationPreservationEtaleAdjoin : Prop := ForAllFieldExtensions fun k K _ _ _ => ∀ (O : ValuationSubring K) θ (χ : Polynomial k) (δ : Derivation ℤ K K), IsEtaleGenerator O θ χ →
  PreservesValuationRingOn δ O (range (algebraMap k K)) → PreservesValuationRingOn δ O (adjoin k {θ})
def LocalSeparationAndMonogenicity : Prop := ForAllFinGenExtensions fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i, IsValuationAdaptedBasis k O u i → (∃ h, IsIntegral (O.comap (algebraMap (adjoin k (range u)) K)) h ∧ O.valuation h = 1 ∧
    ∀ O', IsValuationAdaptedBasis k O' u i → O' = O ∨ O'.valuation h < 1) ∧
  (IsValuationUniformizer O (u i) → ∃ (θ : K) (χ : Polynomial (adjoin k (range u))), adjoin (adjoin k (range u)) {θ} = ⊤ ∧ IsEtaleGenerator O θ χ)
def DerivationIntegralityExtends : Prop := ForAllFinGenExtensions fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i (δ : Derivation ℤ K K), IsValuationAdaptedBasis k O u i → IsValuationUniformizer O (u i) →
  PreservesValuationRingOn δ O (range (algebraMap k K) ∪ range u) → PreservesValuationRingOn δ O univ
def localJacobianBoundProperties : Prop := ForAllDerivationBases fun k K σ _ _ _ _ _ z D => ∀ O, IsDiscreteValuationRingOver k O → HasLogJacobianValuationBound D O 1 1 (ht z O ^ (2 * Fintype.card σ)) ∧
  (∀ (u : σ → K) i m g γ, IsValuationAdaptedBasis k O u i → IsValuationUniformizer O (u i) → (HasLogJacobianValuationBound D O m g γ ↔ O.valuation g ≤ γ * O.valuation (map_log_jacobian_det D u) ^ m)) ∧
  ∀ m g γ, HasLogJacobianValuationBound D O m g γ → (∀ g', HasLogJacobianValuationBound D O m g' γ → HasLogJacobianValuationBound D O m (g + g') γ) ∧ (∀ m' g' γ', HasLogJacobianValuationBound D O m' g' γ' → HasLogJacobianValuationBound D O (m + m') (g * g') (γ * γ')) ∧
    ∀ a γ', O.valuation a * γ ≤ γ' → HasLogJacobianValuationBound D O m (a * g) γ'
def jacobianBoundUnderEmbedding : Prop := ForAllBaseChangeEmbeddings fun k F L K _ _ _ _ _ _ _ _ j => ∀ (σ τ : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (z : σ → K) D (y : τ → L) D',
  TranscendenceBasisWithDualDerivations (k := k) z D → TranscendenceBasisWithDualDerivations (k := F) y D' → Algebra.IsAlgebraic (adjoin F (range j)) L →
    ∃ φ ≠ 0, ∀ O, IsDiscreteValuationRingOver F O → ∀ u, (∀ i, j (u i) ∈ O) → HasLogJacobianValuationBound D' O 1 (φ * j (map_log_jacobian_det D u)) 1
def BoundedSeminormKernelGenerators : Prop := PrimeDefects fun k F L _ _ _ _ _ _ => ∀ (σ τ : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (z : σ → L) D D' (e : τ ↪ σ),
  TranscendenceBasisWithDualDerivations (k := k) z D → TranscendenceBasisWithDualDerivations (k := F) (z ∘ e) D' → (∀ i ∉ range e, z i ∈ range (algebraMap F L)) →
    (∀ i a, D (e i) a = D' i a) ∧ ∀ O, IsDiscreteValuationRingOver F O → ∀ m g γ, HasLogJacobianValuationBound D O m g γ ↔ HasLogJacobianValuationBound D' O m g γ
def uniformGeneralTypeBound : Prop := ForAllFieldExtensions fun k K _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → K) (x : κ → K), (∀ i, IsAlgebraic (adjoin k (range z)) (x i)) →
  ∃ d ≠ 0, ∃ l, ∀ O : ValuationSubring K, Over k O → O.valuation d * ht x O ≤ ht z O ^ l
def boundedCommonFieldExtension : Prop := ForAllDerivationBases fun k K _ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (x : ι → K), (GeneralType2 k K → ∃ m > 0, ∃ g ≠ 0, TaggedIndex D m (fun O => (ht x O)⁻¹) g) ∧
  (Algebra.IsAlgebraic (adjoin k (range x)) K → ∀ m > 0, ∀ g ≠ 0, TaggedIndex D m (fun O => (ht x O)⁻¹) g → GeneralType2 k K)
def GeneralTypeStableUnderBaseChange : Prop := ForAllBaseChangeEmbeddings fun k F L K _ _ _ _ _ _ _ _ j => GeneralType2 k K → FinitelyGeneratedExtension F L → Algebra.IsAlgebraic (adjoin F (range j)) L → GeneralType2 F L
def GaloisEquivThetaRatios : Prop := ForAllFieldExtensions fun K L _ _ _ => Algebra.IsAlgebraic K L → ∀ g ≠ (0 : L), ∃ e > 0, ∃ N ≠ (0 : K), ∀ (valSubring3 : ValuationSubring K) (a : K),
  (∀ O : ValuationSubring L, O.comap (algebraMap K L) = valSubring3 → O.valuation g ≤ O.valuation (algebraMap K L a)) → valSubring3.valuation N ≤ valSubring3.valuation a ^ e
def GeneralTypeOfHeightBounds : Prop := PrimeDefects fun k K L _ _ _ _ _ _ => ∀ (σ ι κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ] (z : σ → L) D (x : κ → K) M (w : Fin M → ι → K) g,
  TranscendenceBasisWithDualDerivations (k := k) z D → Algebra.IsAlgebraic (adjoin k (range x)) K → Algebra.IsAlgebraic K L → 0 < M → g ≠ 0 →
  (∀ l, ∃ (θ : L) (χ : Polynomial K), adjoin K {θ} = ⊤ ∧ ∀ O, Over k O → (∀ i, algebraMap K L (w l i) ∈ O) → IsEtaleGenerator O θ χ) →
  TaggedIndex D M (fun O => (ht (algebraMap K L ∘ x) O * ∏ l, ht (algebraMap K L ∘ w l) O)⁻¹) g → GeneralType2 k K
def generalTypePureTranscendentalDescent : Prop := ForAllBaseChangeEmbeddings fun k F L K _ _ _ _ _ _ _ _ j => ∀ n (s : Fin n → F), AlgebraicIndependent k s → adjoin k (range s) = ⊤ → FinitelyGeneratedExtension k K → GridBoundary F j →
  GeneralType2 F L → GeneralType2 k K
def GeneralTypeDescends : Prop := ForAllBaseChangeEmbeddings fun k F L K _ _ _ _ _ _ _ _ j => FinitelyGeneratedExtension k K → GridBoundary F j → GeneralType2 F L → GeneralType2 k K
def RationalCurveNotGeneralType : Prop := ForAllFieldExtensions fun K L _ _ _ => ∀ t : L, Transcendental K t → adjoin K {t} = ⊤ → ¬ GeneralType2 K L
def valuationBoundedSubspaceEstimate : Prop := ForAllFieldExtensions fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (s : ι → K) (u : K) (m : ℕ), Transcendental k u → ∃ W ≤ span k (range s),
  (∀ f ∈ W, ∀ O : ValuationSubring K, Over k O → O.valuation (u ^ m * f) ≤ maxValuation2 O s) ∧
  Module.finrank k (span k (range s)) ≤ Module.finrank k W + m * Module.finrank k⟮u⟯ (span k⟮u⟯ (range s))
def BaseChangeProperties2 : Prop := (ForAllBaseChangeEmbeddings fun k F L K _ _ _ _ _ _ _ _ j => FinitelyGeneratedExtension k K → FinitenessOverClosure k K → GridBoundary F j → FinitenessOverClosure F L ∧
    (∀ (ι : Type) (ψ : ι → K), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ)) ∧
    ∀ (F' L' : Type) [Field F'] [Field L'] [Algebra k F'] [Algebra F' L'] [Algebra k L'] [IsScalarTower k F' L'] (j' : K →ₐ[k] L') (s : F →ₐ[k] F'),
      GridBoundary F' j' → ∃ α : L →ₐ[k] L', (∀ a, α (j a) = j' a) ∧ ∀ c, α (algebraMap F L c) = algebraMap F' L' (s c)) ∧
  ForAllFieldExtensions fun k K _ _ _ => FinitelyGeneratedExtension k K → ∀ (F : Type) [Field F] [Algebra k F], ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra k L) (_ : IsScalarTower k F L)
    (j : K →ₐ[k] L), GridBoundary F j
def ForAllAlgClosedComplexEmbeddings (p : ∀ (Ω R L I : Type) [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] [DecidableEq I], (I → R →ₐ[Ω] L) → Prop) : Prop :=
  ForAllFieldExtensions fun Ω R _ _ _ => FinitelyGeneratedExtension Ω R → FinitenessOverClosure Ω R → ∀ (L I : Type) [Field L] [Algebra Ω L] [Fintype I] [DecidableEq I] ι, IsIndependentCompositum ι → p Ω R L I ι
def GenericCompositumExists : Prop := (ForAllFieldExtensions fun Ω R _ _ _ => FinitelyGeneratedExtension Ω R → ∀ (I : Type) [Fintype I], ∃ (L : Type) (_ : Field L) (_ : Algebra Ω L) (ι : I → R →ₐ[Ω] L), IsIndependentCompositum ι) ∧
  ForAllAlgClosedComplexEmbeddings fun Ω R L I _ _ _ _ _ _ _ ι => FinitelyGeneratedExtension Ω L ∧ FinitenessOverClosure Ω L ∧ (HasPointsOnFGSubalgebras Ω R → HasPointsOnFGSubalgebras Ω L) ∧
    (∀ (κ : Type) (y : κ → R), IsTranscendenceBasis Ω y → IsTranscendenceBasis Ω fun p : I × κ => ι p.1 (y p.2)) ∧
    (∀ (κ : Type) (ψ : κ → R), LinearIndependent Ω ψ → LinearIndependent Ω fun J : I → κ => ∏ i, ι i (ψ (J i))) ∧
    (∀ i, GridBoundary (⨆ j : {j // j ≠ i}, (ι j.1).fieldRange :) (ι i)) ∧
    ∀ (L' I' : Type) [Field L'] [Algebra Ω L'] [Fintype I'] (ι' : I' → R →ₐ[Ω] L') (e : I ↪ I'), IsIndependentCompositum ι' → ∃ α : L →ₐ[Ω] L', ∀ i a, α (ι i a) = ι' (e i) a
def derivationMatrixRigidity : Prop := ForAllFieldExtensions fun F K _ _ _ => ∀ r (ψ : Fin r → K) (B : Matrix (Fin r) (Fin r) F) (μ : K) (δ : Derivation F K K), GeneralType2 F K → FinitenessOverClosure F K →
  LinearIndependent F ψ → adjoin F {a | ∃ i j, a = ψ i / ψ j} = ⊤ → (∀ i, δ (ψ i) = ∑ j, B i j • ψ j + μ * ψ i) → ∃ c : F, B = Matrix.scalar _ c
def HolomorphicCoordinateHeightComparison : Prop := ForAllFieldExtensions fun k L _ _ _ => ∀ (ι : Type) [Finite ι] (W : ι → IntermediateField k L), (∀ i, GeneralType2 k (W i)) → GeneralType2 k (⨆ i, W i :)
def GeneralTypeSubfieldsBoundedByDescent : Prop := ForAllBaseChangeEmbeddings fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed F → FinitelyGeneratedExtension k K → FinitenessOverClosure k K → GridBoundary F j → ∀ W : IntermediateField F L, GeneralType2 F W →
  ∃ C : IntermediateField k K, GeneralType2 k C ∧ W ≤ adjoin F (j '' C)
def ValuationExtensionExistence : Prop := ForAllFinGenExtensions fun k K σ _ _ _ _ _ => ∀ (z : σ → K) (A : Subalgebra k K) (a : K), IsTranscendenceBasis k z → A.FG → a ∈ A → a ≠ 0 → a⁻¹ ∉ A →
  ∃ (O : ValuationSubring K) (u : σ → K) (i : σ), IsValuationAdaptedBasis k O u i ∧ (A : Set K) ⊆ O ∧ O.valuation a < 1
def adaptedBasisOverFieldTower : Prop := PrimeDefects fun k Ω R _ _ _ _ _ _ => FinitelyGeneratedExtension k R → ∀ (τ κ : Type) [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (u : τ ⊕ κ → R) O i,
  IsTranscendenceBasis k t → IsValuationAdaptedBasis k O u i → Over Ω O ∨ ∃ (u₀ : τ → Ω) (w : κ → R) (i₀ : τ), IsValuationAdaptedBasis k O (Sum.elim (algebraMap Ω R ∘ u₀) w) (.inl i₀) ∧
    IsValuationAdaptedBasis k (O.comap (algebraMap Ω R)) u₀ i₀ ∧ IsValuationUniformizer (O.comap (algebraMap Ω R)) (u₀ i₀) ∧ IsTranscendenceBasis Ω w
def jacobianBoundAtAllValuations : Prop := ForAllDerivationBases fun k _ _ _ _ _ _ _ _ D => ∀ m > 0, ∀ g, TaggedIndex D m (fun _ => 1) g → ∀ O, Over k O → HasLogJacobianValuationBound D O m g 1
end UniformBounds2
