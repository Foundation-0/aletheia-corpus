/- Reading edition
Sets up an abstract framework of closed sets cut out by function families, irreducibility,
dimension, defect, optimal and atypical subvarieties, and theta-coordinate models, then
states the transfer and finiteness principles linking them.
-/

import P.Siegel.S.SiegelThetaAndLieDomainFoundations

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace F
section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet2 : Set A → Prop)
def Closed2 (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ X | ∀ f ∈ T, f τ = 0}
def Subvariety2 (W : Set A) : Prop :=
  Closed2 X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, Closed2 X 𝓕 Y → Closed2 X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def chains2 (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, Subvariety2 X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (chains2 X 𝓕 W)
def sectionMassDefect (W : Set A) : ℤ := (sInf {n | ∃ S, SpecialSet2 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def Optimal2 (V W : Set A) : Prop := Subvariety2 X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', Subvariety2 X 𝓕 W' → W ⊂ W' → W' ⊆ V → sectionMassDefect X 𝓕 SpecialSet2 W < sectionMassDefect X 𝓕 SpecialSet2 W'
def Atypical2 (S V W : Set A) : Prop :=
  ∃ T, SpecialSet2 T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety2 X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def OptFinite2 : Prop := ∀ V, Subvariety2 X 𝓕 V → {W | Optimal2 X 𝓕 SpecialSet2 V W}.Finite
def AtypFinite2 : Prop :=
  ∀ S V, SpecialSet2 S → Subvariety2 X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical2 X 𝓕 SpecialSet2 S V Q) ∧ ∀ W, Atypical2 X 𝓕 SpecialSet2 S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def hasSpecialClosure : Prop := (∀ S, SpecialSet2 S → Subvariety2 X 𝓕 S) ∧
  ∀ W, Subvariety2 X 𝓕 W → ∃ S, IsLeast {S | SpecialSet2 S ∧ W ⊆ S} S
structure NoetherianClosedSystem : Prop where
  empty : Closed2 X 𝓕 ∅
  union : ∀ Y Z, Closed2 X 𝓕 Y → Closed2 X 𝓕 Z → Closed2 X 𝓕 (Y ∪ Z)
  wf : ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, Closed2 X 𝓕 Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
  bdd : BddAbove (chains2 X 𝓕 X)
structure IsZeroLocusCorrespondence (R : A → A → Prop) : Prop where
  mem : ∀ τ τ', R τ τ' → τ ∈ X ∧ τ' ∈ X
  left : ∀ τ ∈ X, ∃ τ', R τ τ'
  right : ∀ τ' ∈ X, ∃ τ, R τ τ'
  fwd : ∀ f ∈ 𝓕, ∃ f' ∈ 𝓕, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)
  bwd : ∀ f' ∈ 𝓕, ∃ f ∈ 𝓕, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)
def relImage (R : A → A → Prop) (W : Set A) : Set A := {τ' | ∃ τ ∈ W, R τ τ'}
def hom_isSaturated {G : Type} [Group G] (a : G → A → A) (Γ : Subgroup G) (W : Set A) : Set A :=
  {τ | ∃ γ ∈ Γ, ∃ τ' ∈ W, τ = a γ τ'}
end

section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)
def formsOver (K : Set ℂ) : Set (A → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ f = fun τ => eval (θ τ) P}
abbrev coordForm : Set (A → ℂ) := formsOver θ Set.univ
structure ImportedModel (𝒯 : Finset (Finset κ)) : Prop where
  ne : ∀ τ ∈ X, θ τ ≠ 0
  ratIndicator : ∀ τ ∈ X, ∃ T ∈ 𝒯, ∏ i ∈ T, θ τ i ≠ 0
  image : ∀ x : κ → ℂ, x ≠ 0 → (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ X, eval (θ τ) P = 0) → eval x P = 0) →
      ∃ τ ∈ X, NonzeroScalarProportional (θ τ) x
def embed2 (c₀ : κ) (τ : A) (c : κ) : ℂ := θ τ c / θ τ c₀
def hSegment (c₀ : κ) (W : Set A) : Ideal (MvPolynomial κ ℂ) := vanishingIdeal ℂ (embed2 θ c₀ '' {τ ∈ W | θ τ c₀ ≠ 0})
def gradingPoly (P : Ideal (MvPolynomial κ ℂ)) : Set A :=
  {τ ∈ X | ∀ Q ∈ P, ∀ k, Q.IsHomogeneous k → eval (θ τ) Q = 0}
def pointClosureOver (K : Set ℂ) (p : A) : Set A := {τ ∈ X | ∀ f ∈ formsOver θ K, f p = 0 → f τ = 0}
def idealDefinedOver (K : Set ℂ) (W : Set A) : Prop := ∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
  (∀ τ ∈ W, eval (θ τ) P = 0) → P ∈ Submodule.span ℂ
    {Q : MvPolynomial κ ℂ | Q.IsHomogeneous k ∧ (∀ m, Q.coeff m ∈ K) ∧ ∀ τ ∈ W, eval (θ τ) Q = 0}
def GaloisRelated (σ : ℂ ≃+* ℂ) (p p' : A) : Prop := p ∈ X ∧ p' ∈ X ∧ NonzeroScalarProportional (fun i => σ (θ p i)) (θ p')
def IsOptimalAt (sp : A → Set A) (V : Set A) (p : A) : Prop := ∃ W, Subvariety2 X (coordForm θ) W ∧ p ∈ W ∧ W ⊆ V ∧
  1 ≤ dim X (coordForm θ) W ∧ ∀ τ ∈ W, dim X (coordForm θ) (sp τ) ≤ dim X (coordForm θ) (sp p) + dim X (coordForm θ) W
end
def AlgNumbers : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield
def BoundedAlgebraicDegree {κ : Type} (E : Subfield ℂ) (d : ℕ) (x : κ → ℂ) : Prop :=
  ∃ L : IntermediateField E ℂ, FiniteDimensional E L ∧ Module.finrank E L ≤ d ∧ ∀ c₀ c, x c / x c₀ ∈ L
def indepModIdeal {κ : Type} {r : ℕ} (P : Ideal (MvPolynomial κ ℂ)) (j : Fin r → κ) : Prop :=
  ∀ R : MvPolynomial (Fin r) ℂ, rename j R ∈ P → R = 0
def transcendenceRank2 {κ : Type} (P : Ideal (MvPolynomial κ ℂ)) : ℕ := sSup {r | ∃ j : Fin r → κ, indepModIdeal P j}
def definingIdealOver {κ : Type} (K : Set ℂ) (x : κ → ℂ) : Ideal (MvPolynomial κ ℂ) :=
  Ideal.span {P | (∀ m, P.coeff m ∈ K) ∧ eval x P = 0}
section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (SpecialSet2 : Set A → Prop) (sp : A → Set A) (KernelTestBounds : Set A → ℕ → Prop)
structure Spec (ζ : ℂ) : Prop where
  top : SpecialSet2 X
  sub : ∀ S, SpecialSet2 S → Subvariety2 X (coordForm θ) S ∧ idealDefinedOver θ AlgNumbers S
  least : ∀ p ∈ X, IsLeast {S | SpecialSet2 S ∧ p ∈ S} (sp p)
  is_galois_of_algebraic_alg_closed : ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p ∈ X, ∃ p', GaloisRelated X θ σ p p' ∧ dim X (coordForm θ) (sp p') = dim X (coordForm θ) (sp p)
  fin : ∀ N, {S | SpecialSet2 S ∧ KernelTestBounds S N}.Finite
def polyComplexityBound (E : Subfield ℂ) : Prop :=
  ∃ c k : ℕ, ∀ d : ℕ, ∀ p ∈ X, BoundedAlgebraicDegree E d (θ p) → ∃ N ≤ c * d ^ k, KernelTestBounds (sp p) N
def largeCountForcesFamily : Prop := ∀ V, Closed2 X (coordForm θ) V → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (r T : ℕ) (S : Finset A), 1 ≤ T →
  (∀ p ∈ S, p ∈ V ∧ dim X (coordForm θ) (sp p) = r ∧ ∃ N ≤ T, KernelTestBounds (sp p) N) →
  (∀ p ∈ S, ∀ q ∈ S, NonzeroScalarProportional (θ p) (θ q) → p = q) → C * (T : ℝ) ^ ε < S.card → ∃ p ∈ S, IsOptimalAt X θ sp V p
end

theorem closed_siegel_eq (𝓕 : Set (CoordinateFamily g → ℂ)) : Siegel2.Closed2 𝓕 = Closed2 (siegelProof g) 𝓕 := rfl
theorem subvariety_siegel_eq (𝓕 : Set (CoordinateFamily g → ℂ)) : Siegel2.Subvariety2 𝓕 = Subvariety2 (siegelProof g) 𝓕 := rfl
theorem chains_siegel_eq (𝓕 : Set (CoordinateFamily g → ℂ)) : Siegel2.chains2 𝓕 = chains2 (siegelProof g) 𝓕 := rfl
theorem dim_eq3 (𝓕 : Set (CoordinateFamily g → ℂ)) : Siegel2.dim 𝓕 = dim (siegelProof g) 𝓕 := rfl
theorem optFinite_siegel_eq (𝓕 : Set (CoordinateFamily g → ℂ)) (Γ : Subgroup (SubFamily g)) :
    Siegel2.OptFinite2 𝓕 Γ = OptFinite2 (siegelProof g) 𝓕 (IsSpecialSet Γ) := rfl
theorem atypFinite_siegel_eq (𝓕 : Set (CoordinateFamily g → ℂ)) (Γ : Subgroup (SubFamily g)) :
    Siegel2.AtypFinite2 𝓕 Γ = AtypFinite2 (siegelProof g) 𝓕 (IsSpecialSet Γ) := rfl
theorem level_forms_eq_coordForm (M : ℕ) : (thetaForms M : Set (CoordinateFamily g → ℂ)) = coordForm (thetaConstantAtLevel M) := rfl
theorem orbit_eq_saturation (Γ : Subgroup (SubFamily g)) : orbitSet Γ = hom_isSaturated (fun γ : SubFamily g => act2 γ.1) Γ := rfl
theorem supportDegree_siegel_eq (E : Subfield ℂ) (M d : ℕ) (τ : CoordinateFamily g) : Siegel2.BoundedAlgebraicDegree E M d τ = BoundedAlgebraicDegree E d (thetaConstantAtLevel M τ) := rfl

def LevelThreeSpecialSetSpec : Prop := ∀ (B R : Type) [CommRing B] [CommRing R] [IsDomain R] [Algebra B R] [Algebra.FiniteType B R],
  Function.Injective (algebraMap B R) → ∀ h : R, h ≠ 0 → ∃ D : B, D ≠ 0 ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : B →+* Ω), φ D ≠ 0 →
      ∃ ψ : R →+* Ω, ψ h ≠ 0 ∧ ∀ b, ψ (algebraMap B R b) = φ b
def AdjointPairs : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)), P.IsPrime →
  (∀ r, r ≤ transcendenceRank2 P ↔ ∃ j : Fin r → κ, indepModIdeal P j) ∧ transcendenceRank2 P ≤ Fintype.card κ ∧
  (∀ P', P'.IsPrime → P < P' → transcendenceRank2 P' < transcendenceRank2 P) ∧
  ∀ h ∉ P, ∀ r, transcendenceRank2 P = r + 1 → ∃ P', P'.IsPrime ∧ P < P' ∧ h ∉ P' ∧ transcendenceRank2 P' = r
def hMulBound6 : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (x : κ → ℂ),
  (IsAlgClosed K → (definingIdealOver K x).IsPrime) ∧
  (∀ Q ∈ definingIdealOver K x, ∀ k, Q.IsHomogeneous k → Q ∈ Submodule.span ℂ
    {P : MvPolynomial κ ℂ | P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ eval x P = 0}) ∧
  ∀ (r : ℕ) (j : Fin r → κ), indepModIdeal (definingIdealOver K x) j ↔ AlgebraicIndependent K (x ∘ j)
def domainAutomorphismProperties : Prop := ∀ L : Subfield ℂ, Countable L →
  (∀ ι : L →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : L, σ y = ι y) ∧ ∀ r : ℕ, ∃ t : Fin r → ℂ, AlgebraicIndependent L t
def GaloisTransitivity : Prop := ∀ E : Subfield ℂ, Countable E →
  (∀ (r : ℕ) (b t : Fin r → ℂ), AlgebraicIndependent E b → AlgebraicIndependent E t →
    ∃ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) ∧ ∀ i, σ (b i) = t i) ∧
  (∀ x : ℂ, {y | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ E, σ e = e) ∧ y = σ x}.Countable → IsAlgebraic E x) ∧
  ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), x ≠ 0 → (∀ c₀ c, IsAlgebraic E (x c / x c₀)) →
    ∃ (d : ℕ) (σ : Fin d → ℂ ≃+* ℂ), (∀ i, ∀ y ∈ E, σ i y = y) ∧ (∀ i, BoundedAlgebraicDegree E d fun c => σ i (x c)) ∧
      BoundedAlgebraicDegree E d x ∧ ∀ i i', NonzeroScalarProportional (fun c => σ i (x c)) (fun c => σ i' (x c)) → i = i'
def GenericPointOverCountable : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (K : Set ℂ), P.IsPrime → K.Countable →
  ∃ x ∈ zeroLocus ℂ P, ∀ Q : MvPolynomial κ ℂ, (∀ m, Q.coeff m ∈ K) → eval x Q = 0 → Q ∈ P
def BoundedDegreeSpecialization : Prop := ∀ s : Finset ℂ, ∃ e : ℕ, ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (c₀ : κ) (d : ℕ)
  (G : MvPolynomial κ ℂ), x c₀ = 1 → BoundedAlgebraicDegree (Subfield.closure (s : Set ℂ)) d x → (∀ m, G.coeff m ∈ AlgNumbers) →
    eval x G ≠ 0 → ∃ x' ∈ zeroLocus ℂ (definingIdealOver AlgNumbers x), eval x' G ≠ 0 ∧ BoundedAlgebraicDegree ⊥ (e * d) x'

def hNPos4 : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)), NoetherianClosedSystem X 𝓕 →
  (∀ Y Z, Closed2 X 𝓕 Y → Closed2 X 𝓕 Z → Closed2 X 𝓕 (Y ∩ Z)) ∧
  (∀ W, Closed2 X 𝓕 W → {Y | Maximal (fun Y => Subvariety2 X 𝓕 Y ∧ Y ⊆ W) Y}.Finite ∧
    W = ⋃₀ {Y | Maximal (fun Y => Subvariety2 X 𝓕 Y ∧ Y ⊆ W) Y}) ∧
  (∀ 𝒞 : Set (Set A), 𝒞.Finite → (∀ Y ∈ 𝒞, Closed2 X 𝓕 Y) → Closed2 X 𝓕 (⋃₀ 𝒞) ∧
    ∀ W, Subvariety2 X 𝓕 W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y) ∧
  (∀ W W', W ⊆ W' → dim X 𝓕 W ≤ dim X 𝓕 W') ∧
  ∀ W, Subvariety2 X 𝓕 W → IsGreatest (chains2 X 𝓕 W) (dim X 𝓕 W) ∧
    ∀ W', Subvariety2 X 𝓕 W' → W ⊂ W' → dim X 𝓕 W < dim X 𝓕 W'
def ApproximateQuadraticFormPrinciple : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet2 : Set A → Prop),
  NoetherianClosedSystem X 𝓕 → hasSpecialClosure X 𝓕 SpecialSet2 → OptFinite2 X 𝓕 SpecialSet2 → AtypFinite2 X 𝓕 SpecialSet2
def HasPairedFlagTransfer : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (R : A → A → Prop), IsZeroLocusCorrespondence X 𝓕 R →
  IsZeroLocusCorrespondence X 𝓕 (flip R) ∧ ∀ W, Closed2 X 𝓕 W → Closed2 X 𝓕 (relImage R W) ∧ (∀ τ τ', R τ τ' → (τ ∈ W ↔ τ' ∈ relImage R W)) ∧
    relImage (flip R) (relImage R W) = W ∧ (Subvariety2 X 𝓕 W → Subvariety2 X 𝓕 (relImage R W)) ∧
    chains2 X 𝓕 (relImage R W) = chains2 X 𝓕 W
def QuotientByGroupTransfer : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Γ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (SpecialSet2 isSpecial : Set A → Prop), NoetherianClosedSystem X 𝓕 →
  (∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ)) →
  (∀ W, Closed2 X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, Closed2 X 𝓕 (a γ '' W)) →
  (∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ hom_isSaturated a Γ W = W) →
  (∀ S, SpecialSet2 S → ∀ γ ∈ Γ, SpecialSet2 (a γ '' S)) → (∀ S', isSpecial S' ↔ ∃ S, SpecialSet2 S ∧ S' = hom_isSaturated a Γ S) → hasSpecialClosure X 𝓕 SpecialSet2 →
  NoetherianClosedSystem X 𝓕' ∧ (∀ W, Subvariety2 X 𝓕 W → Subvariety2 X 𝓕' (hom_isSaturated a Γ W)) ∧ chains2 X 𝓕' X = chains2 X 𝓕 X ∧
    hasSpecialClosure X 𝓕' isSpecial ∧ (OptFinite2 X 𝓕 SpecialSet2 → OptFinite2 X 𝓕' isSpecial)

def OperatorAnticommutators : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, ImportedModel X θ 𝒯 →
  (∀ Y ⊆ X, Y.Nonempty → (∀ f ∈ coordForm θ, ∀ f' ∈ coordForm θ, (∀ τ ∈ Y, f τ * f' τ = 0) →
      (∀ τ ∈ Y, f τ = 0) ∨ ∀ τ ∈ Y, f' τ = 0) →
    Subvariety2 X (coordForm θ) {τ ∈ X | ∀ f ∈ coordForm θ, (∀ y ∈ Y, f y = 0) → f τ = 0}) ∧ ∀ c₀,
  (∀ W, Subvariety2 X (coordForm θ) W → (∃ τ ∈ W, θ τ c₀ ≠ 0) → (hSegment θ c₀ W).IsPrime ∧ gradingPoly X θ (hSegment θ c₀ W) = W ∧
    ∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ hSegment θ c₀ W) ∧
  ∀ P : Ideal (MvPolynomial κ ℂ), hSegment θ c₀ X ≤ P →
    (∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) → ∃ τ ∈ gradingPoly X θ P, θ τ c₀ ≠ 0 ∧ embed2 θ c₀ τ = x) ∧
    (P.IsPrime → (∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ P) →
      Subvariety2 X (coordForm θ) (gradingPoly X θ P) ∧ hSegment θ c₀ (gradingPoly X θ P) = P)
def ModelDimensionFormula : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, ImportedModel X θ 𝒯 → NoetherianClosedSystem X (coordForm θ) ∧
  ∀ W c₀, Subvariety2 X (coordForm θ) W → (∃ τ ∈ W, θ τ c₀ ≠ 0) → dim X (coordForm θ) W = transcendenceRank2 (hSegment θ c₀ W)
def ProductExpansionNormBounds : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ),
  (∀ W, Closed2 X (coordForm θ) W → (∃ s : Finset ℂ, Closed2 X (formsOver θ (Subfield.closure (s : Set ℂ))) W) ∧
    (∀ K, idealDefinedOver θ K W → Closed2 X (formsOver θ K) W) ∧
    ∀ E : Finset A, (∀ τ ∈ E, τ ∈ X ∧ τ ∉ W) → ∃ f ∈ coordForm θ, (∀ τ ∈ W, f τ = 0) ∧ ∀ τ ∈ E, f τ ≠ 0) ∧
  ∀ (K : Subfield ℂ) (W Y : Set A), Y ⊆ W → (∀ τ ∈ Y, θ τ ≠ 0 ∧ ∀ c₀ c, embed2 θ c₀ τ c ∈ K) →
    (∀ f ∈ coordForm θ, (∀ τ ∈ Y, f τ = 0) → ∀ τ ∈ W, f τ = 0) → idealDefinedOver θ K W
def BinaryPolynomial2 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, ImportedModel X θ 𝒯 →
  (∀ (W : Set A) (K : Set ℂ), Subvariety2 X (coordForm θ) W → K.Countable → ∃ p ∈ W, W ⊆ pointClosureOver X θ K p) ∧
  (idealDefinedOver θ AlgNumbers X → ∀ K : Subfield ℂ, IsAlgClosed K → ∀ p ∈ X, Subvariety2 X (coordForm θ) (pointClosureOver X θ K p) ∧
    ∀ c₀, θ p c₀ ≠ 0 → hSegment θ c₀ (pointClosureOver X θ K p) = definingIdealOver K (embed2 θ c₀ p) ∧
      ∀ r, r ≤ dim X (coordForm θ) (pointClosureOver X θ K p) ↔ ∃ j : Fin r → κ, AlgebraicIndependent K (embed2 θ c₀ p ∘ j))
def hErrorNonneg2 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 SpecialSet2 sp KernelTestBounds ζ,
  ImportedModel X θ 𝒯 → Spec X θ SpecialSet2 sp KernelTestBounds ζ → hasSpecialClosure X (coordForm θ) SpecialSet2 ∧
  (∀ K : Subfield ℂ, IsAlgClosed K → ∀ p ∈ X, pointClosureOver X θ K p ⊆ sp p ∧ ∀ W, p ∈ W → W ⊆ pointClosureOver X θ K p →
    sectionMassDefect X (coordForm θ) SpecialSet2 W = dim X (coordForm θ) (sp p) - dim X (coordForm θ) W) ∧
  ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → IsZeroLocusCorrespondence X (coordForm θ) (GaloisRelated X θ σ) ∧ ∀ p p', GaloisRelated X θ σ p p' →
    dim X (coordForm θ) (sp p') = dim X (coordForm θ) (sp p) ∧ ∀ K : Set ℂ, (∀ y ∈ K, σ y = y) →
      pointClosureOver X θ K p' = pointClosureOver X θ K p ∧ ∀ V, Closed2 X (formsOver θ K) V →
        (p ∈ V ↔ p' ∈ V) ∧ (IsOptimalAt X θ sp V p' → IsOptimalAt X θ sp V p)
def hProductNonneg2 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 SpecialSet2 sp KernelTestBounds ζ,
  ImportedModel X θ 𝒯 → Spec X θ SpecialSet2 sp KernelTestBounds ζ → polyComplexityBound X θ sp KernelTestBounds ⊥ →
    ∀ s : Finset ℂ, polyComplexityBound X θ sp KernelTestBounds (Subfield.closure (s : Set ℂ))
def hFirstProduct2 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 SpecialSet2 sp KernelTestBounds ζ,
  ImportedModel X θ 𝒯 → Spec X θ SpecialSet2 sp KernelTestBounds ζ → largeCountForcesFamily X θ sp KernelTestBounds → ∀ E : Subfield ℂ, Countable E → ζ ∈ E →
  polyComplexityBound X θ sp KernelTestBounds E → ∀ V, Closed2 X (formsOver θ E) V →
    {S | ∃ p ∈ V, (∀ c₀ c, IsAlgebraic E (embed2 θ c₀ p c)) ∧ ¬ IsOptimalAt X θ sp V p ∧ S = sp p}.Finite
def hRate2 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 SpecialSet2 sp KernelTestBounds ζ,
  ImportedModel X θ 𝒯 → Spec X θ SpecialSet2 sp KernelTestBounds ζ → ∀ K : Subfield ℂ, Countable K → IsAlgClosed K →
  ∀ V, Closed2 X (formsOver θ K) V → ∀ p ∈ X, Optimal2 X (coordForm θ) SpecialSet2 V (pointClosureOver X θ K p) →
  ∀ (c₀ : κ) (j : Fin (dim X (coordForm θ) (pointClosureOver X θ K p)) → κ), θ p c₀ ≠ 0 → AlgebraicIndependent K (embed2 θ c₀ p ∘ j) →
    ¬ IsOptimalAt X θ sp {τ ∈ V | ∀ i, θ τ (j i) = embed2 θ c₀ p (j i) * θ τ c₀} p
def OptimalFinitenessFromBounds : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 SpecialSet2 sp KernelTestBounds ζ,
  ImportedModel X θ 𝒯 → Spec X θ SpecialSet2 sp KernelTestBounds ζ → polyComplexityBound X θ sp KernelTestBounds ⊥ → largeCountForcesFamily X θ sp KernelTestBounds → OptFinite2 X (coordForm θ) SpecialSet2
end F

end Siegel2
