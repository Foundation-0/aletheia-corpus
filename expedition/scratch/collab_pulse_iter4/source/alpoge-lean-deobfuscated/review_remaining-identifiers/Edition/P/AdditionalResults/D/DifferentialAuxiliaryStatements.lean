/- Reading edition
Defines certificate structures and propositions about derivation-bounded elements over
valuation rings, including existence of certificates, tensor auxiliaries, derivation
chains and independent bases with controlled height.
-/

import P.AdditionalResults.W.WronskianCertificatesAndFiberPowerCriteria

set_option autoImplicit false
noncomputable section
namespace DifferentialHeightBounds
open IntermediateField GT BoundContext DerivationHeights.Frame2.J Submodule Set UniformBounds2 Classical Pointwise
open Coordinates4 (Qbar)
section cmFieldPropertiesProof
variable {k Ω R L κ τ ι I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
def HasNonzero (T : Finset R) : Prop := ∃ a ∈ T, a ≠ 0
def maxValuation (O : ValuationSubring R) (T : Finset R) : O.ValueGroup := T.sup O.valuation
variable (Ω) in
structure DerivativeCertificate (y : κ → R) (D : κ → R → R) (x : ι → R) (θ : R) (e N : ℕ) (U : Submodule Ω R) : Prop where
  mem : insert 1 (range y) ⊆ range x
  ne : θ ≠ 0
  cert : span Ω {θ} * toFamily2 Ω x ^ (N + e * (Fintype.card κ + 1) + 1) ≤ HasUniformBound Ω D x ^ e * U * toFamily2 Ω x ^ N
def HasDerivationBasis (D : κ → Derivation Ω R R) (T : Finset R) (e : ℕ) : Prop := 0 < e ∧ HasNonzero T ∧ ∃ θ ≠ 0, ∃ S : Finset R, 1 ∈ S ∧ adjoin Ω (S : Set R) = ⊤ ∧ ∀ a ∈ S, TaggedIndex D e (maxValuation · T) (θ * a)
def ValuationDerivativeBound [Algebra k L] (D : τ → Derivation k L L) (s : ℕ) (w : ∀ O : ValuationSubring L, O.ValueGroup) (q : ValuationSubring L → Prop) (g : L) : Prop :=
  ∀ O, IsDiscreteValuationRingOver k O → (∀ β, w O < O.valuation β ^ s → HasLogJacobianValuationBound D O 1 g (O.valuation β)) ∧ (q O → HasLogJacobianValuationBound D O 1 g 1)
variable [Algebra Ω L] [Fintype I] [DecidableEq I] [Algebra k L] (t : τ → Ω) (y : κ → R) (j : I → R →ₐ[Ω] L)
variable (k) in
def SatisfiesDerivativeBound (m : ℕ) (b : Finset Ω) (T : Finset R) (g : L) : Prop :=
  ∀ D, TranscendenceBasisWithDualDerivations (k := k) (Z t y j) D → TaggedIndex D m (fun O => maxValuation O (b.image (algebraMap Ω L)) * ∏ i, maxValuation O (T.image (j i))) g
variable (k) in
def IsDerivationBounded (s : ℕ) (b₀ : Finset Ω) (w a b : Finset R) (g : L) : Prop := ∀ D, TranscendenceBasisWithDualDerivations (k := k) (Z t y j) D →
  ValuationDerivativeBound D s (fun O => ht (algebraMap Ω L ∘ t) O ^ (Fintype.card τ * s) * ∏ i, maxValuation O (w.image (j i)))
    (fun O => (∀ c ∈ b₀, algebraMap Ω L c ∈ O) ∧ ∀ i, maxValuation O (b.image (j i)) ≤ maxValuation O (a.image (j i))) g
variable (Ω) in
structure LaurentPoly (D : κ → Derivation Ω R R) (s : ℕ) (w a b : Finset R) (V : Submodule Ω R) : Prop where
  top : adjoin Ω (range y) = ⊤
  pos : 0 < s
  gen : adjoin Ω {c | ∃ g ∈ w, ∃ g' ∈ w, c = g / g'} = ⊤
  hScaleBound47 : ∃ ρ ≠ 0, ∀ O, Over Ω O → O.valuation ρ * ht y O ^ ((Fintype.card κ + 3) * s) ≤ maxValuation O w
  off : ∃ ρ ≠ 0, ∀ O, Over Ω O → maxValuation O b ≤ maxValuation O a → maxValuation O w ≤ 1 ∧ O.valuation ρ * ht y O ≤ 1
  fg : V.FG
  mem : ∀ g, ValuationDerivativeBound D s (maxValuation · w) (fun O => maxValuation O b ≤ maxValuation O a) g → g ∈ V
end cmFieldPropertiesProof
def ForAllTranscendenceSetups (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D, FinitelyGeneratedExtension k Ω → IsTranscendenceBasis k t → TranscendenceBasisWithDualDerivations y D → FinitenessOverClosure Ω R → p Ω R τ κ t y D

def LocalBoundsFromGlobalBound : Prop := ForAllDerivationBases fun k _ _ _ _ _ _ _ _ D => ∀ m w g, HasNonzero w → TaggedIndex D m (maxValuation · w) g → ∀ O, Over k O → HasLogJacobianValuationBound D O m g (maxValuation O w)
def ReductionPreservesFrame : Prop := PrimeDefects fun k Ω R _ _ _ _ _ _ => ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (y : κ → R) D, TranscendenceBasisWithDualDerivations (k := Ω) y D → ∀ m w (G : Finset R), HasNonzero w → (∀ g ∈ G, TaggedIndex D m (maxValuation · w) g) →
  ∃ b : Finset Ω, 1 ∈ b ∧ ∀ O, Over k O → ∀ g ∈ G, HasLogJacobianValuationBound D O m g (maxValuation O (b.image (algebraMap Ω R)) * maxValuation O w)
def ProductValuationBound : Prop := ForAllCharZeroFields fun k _ => ForAllTranscendenceSetups k fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ (I : Type) [Fintype I] [DecidableEq I], ForAllIndependentEmbeddings k Ω R I fun L _ _ _ _ j =>
  ∀ D', TranscendenceBasisWithDualDerivations (k := k) (Z t y j) D' → ∀ (O : ValuationSubring L) m (g a : I → R), (∀ i, HasLogJacobianValuationBound D (O.comap (j i : R →+* L)) m (g i) ((O.comap (j i : R →+* L)).valuation (a i))) →
    HasLogJacobianValuationBound D' O m (∏ i, j i (g i)) (ht (algebraMap Ω L ∘ t) O ^ (2 * Fintype.card τ * m) * O.valuation (∏ i, j i (a i)))
def BaseChangeCompatibility : Prop := ForAllBaseChangeEmbeddings fun k F _ K _ _ _ _ _ _ _ _ j => FinitenessOverClosure k K → GridBoundary F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D', TranscendenceBasisWithDualDerivations (k := k) z D → TranscendenceBasisWithDualDerivations (k := F) (j ∘ z) D' →
  ∀ m T, (∀ g, TaggedIndex D' m (maxValuation · (T.image j)) (j g) ↔ TaggedIndex D m (maxValuation · T) g) ∧ ∀ g, TaggedIndex D' m (maxValuation · (T.image j)) g → g ∈ span F (j '' {g | TaggedIndex D m (maxValuation · T) g})
def SpanMembershipProperty : Prop := ForAllCharZeroFields fun k _ => ForAllTranscendenceSetups k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ (I : Type) [Fintype I] [DecidableEq I], ForAllIndependentEmbeddings k Ω R I fun _ _ _ _ _ j =>
  ∀ m b T g, SatisfiesDerivativeBound k t y j m b T g → g ∈ ∏ i, (span Ω {g | TaggedIndex D m (maxValuation · T) g}).map (j i).toLinearMap
def ExistsDerivativeCertificate : Prop := ForAllDerivationBases fun Ω R _ _ _ _ _ _ y D => ∀ T e, HasDerivationBasis D T e → ∃ l > 0, ∃ (M : ℕ) (x : Fin M → R) (θ : R) (N : ℕ), DerivativeCertificate Ω y (D ·) x θ (e * l) N (span Ω T ^ l)
def CertificateSubfamilyBounds : Prop := ForAllDerivationBases fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N (T : Finset R), DerivativeCertificate Ω y (D ·) x θ e N (span Ω T) → ∀ a, Fintype.card κ + 1 ≤ a →
  SubFamily Ω (D ·) x θ a 1 ≠ ⊥ ∧ ∀ g ∈ SubFamily Ω (D ·) x θ a 1, TaggedIndex D (e * a + 1) (maxValuation · (T ^ a)) g
def ExistsNonzeroTensorAuxiliary : Prop := ForAllTranscendenceSetups Qbar fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ T e, HasDerivationBasis D T e → ∃ A > 0, ∃ b : Finset Ω,
  ∀ (I : Type) [Fintype I] [DecidableEq I], ForAllIndependentEmbeddings Qbar Ω R I fun _ _ _ _ _ j => ∃ g ≠ 0, SatisfiesDerivativeBound Qbar t y j (e * A + 1) b (T ^ A) g
def IdealPowerBoundStatement : Prop := ForAllDerivationBases fun Ω R κ _ _ _ _ _ y D => ∀ s w a b V, LaurentPoly Ω y D s w a b V → ∃ N > 1, ∃ ρ ≠ 0,
  span Ω {ρ} * span Ω (insert 1 (range y)) ^ ((Fintype.card κ + 2) * (s * N)) ≤ span Ω (w : Set R) ^ N
def ExistsBoundedDerivationChain : Prop := ForAllDerivationBases fun Ω R _ _ _ _ _ _ y _ => adjoin Ω (range y) = ⊤ → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (W : Submodule Ω R) (ρ : R) n c,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → W.FG → ρ ≠ 0 → ∃ (A : ℕ) (K : ℕ → Submodule Ω R), ImportedChain (δ ·) W K n ∧
    ∀ i ≤ n, K i ≠ ⊥ ∧ K i ≤ span Ω {ρ ^ (A + c)} * span Ω (insert 1 (range y)) ^ A
def ExistsIndependentAuxiliaryBasis : Prop := ForAllTranscendenceSetups Qbar fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ s w a b V, LaurentPoly Ω y D s w a b V → ∃ (r : ℕ) (ψ : Fin r → R) (h : R) (b₀ : Finset Ω),
  LinearIndependent Ω ψ ∧ (∀ i, ψ i ∈ V) ∧ h ≠ 0 ∧ (∀ c ∈ insert 1 (range y), h * c ∈ toFamily2 Ω ψ) ∧
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), ForAllIndependentEmbeddings Qbar Ω R (Λ × Fin r) fun _ _ _ _ _ j => IsDerivationBounded Qbar t y j s b₀ w a b (g • commutator3 ψ j)
def PowerProductBoundStatement : Prop := ForAllCharZeroFields fun k _ => ForAllTranscendenceSetups k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ s > 0, ∀ (b₀ : Finset Ω) (w a b a' b' : Finset R), HasNonzero w → a ⊆ b → a' ⊆ b' →
  (∀ O, Over Ω O → maxValuation O b ≤ maxValuation O a → maxValuation O a' ≤ maxValuation O w * maxValuation O b') → ∃ b₁ : Finset Ω, 1 ∈ b₁ ∧ ∀ (I : Type) [Fintype I] [DecidableEq I], ForAllIndependentEmbeddings k Ω R I fun _ _ _ _ _ j =>
    ∀ g, IsDerivationBounded k t y j s b₀ w a b g → ∀ c : I → R, (∀ i, c i ∈ a ^ s * a') → SatisfiesDerivativeBound k t y j s b₁ (w * b ^ s * b') (g ^ s * ∏ i, j i (c i))
def ProductExtensionStatement : Prop := ForAllCharZeroFields fun k _ => ForAllTranscendenceSetups k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ m (b₀ : Finset Ω) (T a b : Finset R), HasNonzero T → HasNonzero a → a ⊆ b →
  (∀ g, TaggedIndex D m (maxValuation · T) g → ∀ c ∈ b, TaggedIndex D m (maxValuation · (T * a)) (g * c)) → ∀ (I : Type) [Fintype I] [DecidableEq I], ForAllIndependentEmbeddings k Ω R I fun _ _ _ _ _ j => ∀ g, SatisfiesDerivativeBound k t y j m b₀ T g →
    ∃ b₁ : Finset Ω, 1 ∈ b₁ ∧ ∀ c : I → R, (∀ i, c i ∈ b ∪ a * b₁.image (algebraMap Ω R)) → SatisfiesDerivativeBound k t y j m (insert 1 b₀) (T * (a * b₁.image (algebraMap Ω R))) (g * ∏ i, j i (c i))
end DifferentialHeightBounds
