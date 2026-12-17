/- Reading edition
Defines control predicates bounding elements at discrete valuations with level-dependent
ramification weights, introduces factored frame data and controlled growth functions, and
states closure properties and local monomial factorization results.
-/

import P.AdditionalResults.B.BoxFiltrationsAndUniformLogExponents

set_option autoImplicit false
noncomputable section
namespace UniformBounds2
open IntermediateField GT BoundContext DerivationHeights.Frame2.J Submodule Set
open Fintype (card)
open Coordinates4 (Qbar)
section cmFieldPropertiesProof
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ]
def AdaptedHeightBound (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) (m : ℕ) (w : ∀ O : ValuationSubring K, O.ValueGroup) (g : K) : Prop :=
  ∀ O, IsDiscreteValuationRingOver k O → ∀ π, IsValuationUniformizer O π → HasLogJacobianValuationBound D O m (g * π ^ (m - m ⌈/⌉ μ O)) (w O)
def UniformLevelControl (D : σ → Derivation k K K) (m : ℕ) (g : K) : Prop := AdaptedHeightBound D (fun _ => m) m (fun _ => 1) g
def HasAdaptedMultipliers (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) : Prop := ∀ n (x : Fin n → K), ∃ m > 0, ∃ g ≠ 0, ∀ a ∈ insert 1 (range x), AdaptedHeightBound D μ m (fun _ => 1) (g * a) ∧ UniformLevelControl D m (g * a)
def FactoredFrameData (y : σ → K) (D : σ → K → K) {M n : ℕ} (x : Fin M → K) (m : ℕ) (s : Fin n → K) {b l : ℕ} (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → σ → K) (N : ℕ) : Prop :=
  insert 1 (range y) ⊆ range x ∧ (∀ i, X i ≠ 0 ∧ X i ∈ range x ∧ (∀ j, X i * e i j ∈ range x) ∧ ∃ o, s o ≠ 0 ∧ (∀ j, X i * s j / s o ∈ range x) ∧
    s o = (∏ j, e i j) * ((Matrix.of fun a c => D a (h i c)).det / ∏ c, h i c) ^ m) ∧ toFamily2 k x ^ (l + 2 + N) ≤ toFamily2 k (X ^ (l + 2)) * toFamily2 k x ^ N
end cmFieldPropertiesProof
abbrev MultiplicityFunction (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] := ∀ (I L : Type) [Field L] [Algebra Ω L], (I → R →ₐ[Ω] L) → ValuationSubring L → ℕ
section
variable (k : Type) {Ω R L κ τ I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] (μ : MultiplicityFunction Ω R) (t : τ → Ω) (y : κ → R)
def MultiplicityFunction.one2 : ValuationSubring R → ℕ := μ Unit R fun _ => .id Ω R
def IsControlledGrowthFunction [Algebra Ω L] [Fintype I] [DecidableEq I] [Algebra k L] (ι : I → R →ₐ[Ω] L) (m c : ℕ) {l : ℕ} (b : Fin l → Ω) (g : L) : Prop :=
  ∀ D, TranscendenceBasisWithDualDerivations (k := k) (Z t y ι) D → AdaptedHeightBound D (μ I L ι) m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) g
structure Scheme2 [Algebra k Ω] (D : κ → Derivation Ω R R) : Prop where
  inv : ∀ (I I' L L' : Type) [Field L] [Algebra Ω L] [Field L'] [Algebra Ω L'] [Fintype I] (ι : I → R →ₐ[Ω] L) (e : I' ≃ I) (α : L ≃ₐ[Ω] L') O, IsIndependentCompositum ι →
    μ I' L' (fun i => (α : L →ₐ[Ω] L').comp (ι (e i))) O = μ I L ι (O.comap (α : L →+* L'))
  fin : ∃ (n : ℕ) (x : Fin n → R), ∀ O, IsDiscreteValuationRingOver Ω O → (∀ i, x i ∈ O) → μ.one2 O = 1
  hundred_le_lam : HasAdaptedMultipliers D μ.one2
  exists_bounded_family3 : ∀ m > 0, ∀ n (g : Fin n → R), (∀ i, AdaptedHeightBound D μ.one2 m (fun _ => 1) (g i) ∧ UniformLevelControl D m (g i)) → ∃ (l : ℕ) (b : Fin l → Ω),
    ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, ForAllIndependentEmbeddings k Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, IsControlledGrowthFunction k μ t y ι m c b (∏ i, ι i (g (J i)))
end
def ForAllEmbeddedDomainCoordinates (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → MultiplicityFunction Ω R → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D μ, FinitelyGeneratedExtension k Ω → IsTranscendenceBasis k t → TranscendenceBasisWithDualDerivations y D → FinitenessOverClosure Ω R → Scheme2 k μ t y D → p Ω R τ κ t y D μ
def ControlAssignmentProperties : Prop := ForAllDerivationBases fun k K _ _ _ _ _ _ _ D => ∀ μ m w, (∃ U : Submodule k K, ∀ g, g ∈ U ↔ AdaptedHeightBound D μ m w g) ∧ (∀ g, TaggedIndex D m w g → AdaptedHeightBound D μ m w g) ∧
  ∀ g, AdaptedHeightBound D μ m w g → (∀ m' w' g', AdaptedHeightBound D μ m' w' g' → AdaptedHeightBound D μ (m + m') (fun O => w O * w' O) (g * g')) ∧ (∀ w' μ', (∀ O, w O ≤ w' O ∧ (μ' O = 0 ∨ 0 < μ O ∧ μ O ≤ μ' O)) → AdaptedHeightBound D μ' m w' g) ∧
    ∀ n (x : Fin n → K), (∀ O, IsDiscreteValuationRingOver k O → (∀ i, x i ∈ O) → μ O = 1) → TaggedIndex D m (fun O => w O * ht x O ^ m) g
def LocalMonomialFactorization : Prop := ForAllDerivationBases fun F K κ _ _ _ _ _ _ D => ∀ m > 0, ∀ s ≠ 0, UniformLevelControl D m s → ∀ O : ValuationSubring K, Over F O → ∃ (l : ℕ) (e : Fin l → K) (h : κ → K),
  (∀ j, e j ∈ O) ∧ (∀ i, ∃ A : Fin l → ℤ, h i = ∏ j, e j ^ A j) ∧ s = (∏ j, e j) * (map_log_jacobian_det D h / ∏ c, h c) ^ m
def FrameFromControlledGenerators : Prop := ForAllDerivationBases fun F K κ _ _ _ _ _ y D => ∀ m > 0, ∀ n (s : Fin n → K), s ≠ 0 → (∀ i, UniformLevelControl D m (s i)) → RatiosGenerate F (range s) →
  ∃ (M b l N c : ℕ) (x : Fin M → K) (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → κ → K) (θ : K), FactoredFrameData (k := F) y (D ·) x m s X e h N ∧ adjoin F (range x) = ⊤ ∧
    θ ≠ 0 ∧ 0 < c ∧ (∀ i, θ * x i ∈ toFamily2 F s ^ c) ∧ ∀ i, ∀ d ≠ (0 : K), ∃ (P : MvPolynomial κ F) (γ : κ →₀ ℕ) (A B : ℕ), γ ∈ P.support ∧
      X i ^ A * (∏ j, e i j) ^ B * (MvPolynomial.aeval (h i) P / (d * ∏ a, h i a ^ γ a)) ∈ toFamily2 F x ^ A
def DerivationFiltrationBound : Prop := ForAllFieldExtensions fun Ω R _ _ _ => ∀ M (x : Fin M → R), ∀ θ ≠ (0 : R), 1 ∈ range x → adjoin Ω (range x) = ⊤ → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (V : Submodule Ω R) ρ,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → V.FG → ∃ c : ℕ, ∃ d ≠ (0 : R), ∀ l : ℕ, ∃ K : ℕ → Submodule Ω R, ImportedChain (δ ·) V K ρ ∧
    (∀ i ≤ ρ, K i ≤ span Ω {θ ^ l} * toFamily2 Ω x ^ c) ∧ θ ^ l * d ∈ K 0
def WindowValuationStep : Prop := ForAllEmbeddedDomainCoordinates Qbar fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), RatioGeneratingBasis Ω ψ ∧ (∀ i, AdaptedHeightBound D μ.one2 m (fun _ => 1) (ψ i)) ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), ForAllIndependentEmbeddings Qbar Ω R (Λ × Fin r) fun _ _ _ _ _ ι => IsControlledGrowthFunction Qbar μ t y ι m c b (g • commutator3 ψ ι)
def ControlledWindowCriterion : Prop := ForAllEmbeddedDomainCoordinates Qbar fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), (∀ i, AdaptedHeightBound D μ.one2 m (fun _ => 1) (ψ i)) ∧
  ∀ n, ForAllIndependentEmbeddings Qbar Ω R (Fin n) fun _ _ _ _ _ ι => ∃ a : (Fin n → Fin r) → Ω, IsControlledGrowthFunction Qbar μ t y ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) ∧ ∑ J, a J • ∏ i, ψ (J i) ≠ 0
end UniformBounds2
