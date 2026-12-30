import ZilberPink.Siegel.Defs

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace F
section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (Spc : Set A → Prop)
def Closed (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ X | ∀ f ∈ T, f τ = 0}
def Subvariety (W : Set A) : Prop :=
  Closed X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, Closed X 𝓕 Y → Closed X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def chains (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, Subvariety X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (chains X 𝓕 W)
def defect (W : Set A) : ℤ := (sInf {n | ∃ S, Spc S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def Optimal (V W : Set A) : Prop := Subvariety X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', Subvariety X 𝓕 W' → W ⊂ W' → W' ⊆ V → defect X 𝓕 Spc W < defect X 𝓕 Spc W'
def Atypical (S V W : Set A) : Prop :=
  ∃ T, Spc T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def OptFinite : Prop := ∀ V, Subvariety X 𝓕 V → {W | Optimal X 𝓕 Spc V W}.Finite
def AtypFinite : Prop :=
  ∀ S V, Spc S → Subvariety X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical X 𝓕 Spc S V Q) ∧ ∀ W, Atypical X 𝓕 Spc S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def Sound0 : Prop := (∀ S, Spc S → Subvariety X 𝓕 S) ∧
  ∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | Spc S ∧ W ⊆ S} S
structure Noeth : Prop where
  empty : Closed X 𝓕 ∅
  union : ∀ Y Z, Closed X 𝓕 Y → Closed X 𝓕 Z → Closed X 𝓕 (Y ∪ Z)
  wf : ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, Closed X 𝓕 Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
  bdd : BddAbove (chains X 𝓕 X)
structure ZeroSetCorrespondence (R : A → A → Prop) : Prop where
  mem : ∀ τ τ', R τ τ' → τ ∈ X ∧ τ' ∈ X
  left : ∀ τ ∈ X, ∃ τ', R τ τ'
  right : ∀ τ' ∈ X, ∃ τ, R τ τ'
  fwd : ∀ f ∈ 𝓕, ∃ f' ∈ 𝓕, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)
  bwd : ∀ f' ∈ 𝓕, ∃ f ∈ 𝓕, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)
def img (R : A → A → Prop) (W : Set A) : Set A := {τ' | ∃ τ ∈ W, R τ τ'}
def sat {G : Type} [Group G] (a : G → A → A) (Γ : Subgroup G) (W : Set A) : Set A :=
  {τ | ∃ γ ∈ Γ, ∃ τ' ∈ W, τ = a γ τ'}
end

section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)
def formsOver (K : Set ℂ) : Set (A → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ f = fun τ => eval (θ τ) P}
abbrev fm : Set (A → ℂ) := formsOver θ Set.univ
structure Model (𝒯 : Finset (Finset κ)) : Prop where
  ne : ∀ τ ∈ X, θ τ ≠ 0
  chi : ∀ τ ∈ X, ∃ T ∈ 𝒯, ∏ i ∈ T, θ τ i ≠ 0
  image : ∀ x : κ → ℂ, x ≠ 0 → (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ X, eval (θ τ) P = 0) → eval x P = 0) →
      ∃ τ ∈ X, Par (θ τ) x
def rat (c₀ : κ) (τ : A) (c : κ) : ℂ := θ τ c / θ τ c₀
def aff (c₀ : κ) (W : Set A) : Ideal (MvPolynomial κ ℂ) := vanishingIdeal ℂ (rat θ c₀ '' {τ ∈ W | θ τ c₀ ≠ 0})
def hz (P : Ideal (MvPolynomial κ ℂ)) : Set A :=
  {τ ∈ X | ∀ Q ∈ P, ∀ k, Q.IsHomogeneous k → eval (θ τ) Q = 0}
def loc (K : Set ℂ) (p : A) : Set A := {τ ∈ X | ∀ f ∈ formsOver θ K, f p = 0 → f τ = 0}
def DefOver (K : Set ℂ) (W : Set A) : Prop := ∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
  (∀ τ ∈ W, eval (θ τ) P = 0) → P ∈ Submodule.span ℂ
    {Q : MvPolynomial κ ℂ | Q.IsHomogeneous k ∧ (∀ m, Q.coeff m ∈ K) ∧ ∀ τ ∈ W, eval (θ τ) Q = 0}
def Conj (σ : ℂ ≃+* ℂ) (p p' : A) : Prop := p ∈ X ∧ p' ∈ X ∧ Par (fun i => σ (θ p i)) (θ p')
def Jump (sp : A → Set A) (V : Set A) (p : A) : Prop := ∃ W, Subvariety X (fm θ) W ∧ p ∈ W ∧ W ⊆ V ∧
  1 ≤ dim X (fm θ) W ∧ ∀ τ ∈ W, dim X (fm θ) (sp τ) ≤ dim X (fm θ) (sp p) + dim X (fm θ) W
end
def Qb : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield
def DegLe {κ : Type} (E : Subfield ℂ) (d : ℕ) (x : κ → ℂ) : Prop :=
  ∃ L : IntermediateField E ℂ, FiniteDimensional E L ∧ Module.finrank E L ≤ d ∧ ∀ c₀ c, x c / x c₀ ∈ L
def AlgebraicIndependentModIdeal {κ : Type} {r : ℕ} (P : Ideal (MvPolynomial κ ℂ)) (j : Fin r → κ) : Prop :=
  ∀ R : MvPolynomial (Fin r) ℂ, rename j R ∈ P → R = 0
def prk {κ : Type} (P : Ideal (MvPolynomial κ ℂ)) : ℕ := sSup {r | ∃ j : Fin r → κ, AlgebraicIndependentModIdeal P j}
def relOver {κ : Type} (K : Set ℂ) (x : κ → ℂ) : Ideal (MvPolynomial κ ℂ) :=
  Ideal.span {P | (∀ m, P.coeff m ∈ K) ∧ eval x P = 0}
section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (Spc : Set A → Prop) (sp : A → Set A) (Cx : Set A → ℕ → Prop)
structure Spec (ζ : ℂ) : Prop where
  top : Spc X
  sub : ∀ S, Spc S → Subvariety X (fm θ) S ∧ DefOver θ Qb S
  least : ∀ p ∈ X, IsLeast {S | Spc S ∧ p ∈ S} (sp p)
  gal : ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p ∈ X, ∃ p', Conj X θ σ p p' ∧ dim X (fm θ) (sp p') = dim X (fm θ) (sp p)
  fin : ∀ N, {S | Spc S ∧ Cx S N}.Finite
def ComplexityBoundOver (E : Subfield ℂ) : Prop :=
  ∃ c k : ℕ, ∀ d : ℕ, ∀ p ∈ X, DegLe E d (θ p) → ∃ N ≤ c * d ^ k, Cx (sp p) N
def Orbit : Prop := ∀ V, Closed X (fm θ) V → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (r T : ℕ) (S : Finset A), 1 ≤ T →
  (∀ p ∈ S, p ∈ V ∧ dim X (fm θ) (sp p) = r ∧ ∃ N ≤ T, Cx (sp p) N) →
  (∀ p ∈ S, ∀ q ∈ S, Par (θ p) (θ q) → p = q) → C * (T : ℝ) ^ ε < S.card → ∃ p ∈ S, Jump X θ sp V p
end

theorem closed_eq (𝓕 : Set (Pt g → ℂ)) : SiegelZilberPink.Closed 𝓕 = Closed (siegel g) 𝓕 := rfl
theorem subvariety_eq (𝓕 : Set (Pt g → ℂ)) : SiegelZilberPink.Subvariety 𝓕 = Subvariety (siegel g) 𝓕 := rfl
theorem chains_eq (𝓕 : Set (Pt g → ℂ)) : SiegelZilberPink.chains 𝓕 = chains (siegel g) 𝓕 := rfl
theorem dim_eq (𝓕 : Set (Pt g → ℂ)) : SiegelZilberPink.dim 𝓕 = dim (siegel g) 𝓕 := rfl
theorem optFinite_eq (𝓕 : Set (Pt g → ℂ)) (Γ : Subgroup (Sp g)) :
    SiegelZilberPink.OptFinite 𝓕 Γ = OptFinite (siegel g) 𝓕 (Special Γ) := rfl
theorem atypFinite_eq (𝓕 : Set (Pt g → ℂ)) (Γ : Subgroup (Sp g)) :
    SiegelZilberPink.AtypFinite 𝓕 Γ = AtypFinite (siegel g) 𝓕 (Special Γ) := rfl
theorem thForms_eq (M : ℕ) : (thForms M : Set (Pt g → ℂ)) = fm (thetaNull₂ M) := rfl
theorem orb_eq (Γ : Subgroup (Sp g)) : orb Γ = sat (fun γ : Sp g => act γ.1) Γ := rfl
theorem degLe_eq (E : Subfield ℂ) (M d : ℕ) (τ : Pt g) : SiegelZilberPink.DegLe E M d τ = DegLe E d (thetaNull₂ M τ) := rfl

def HomExtensionNonvanishing : Prop := ∀ (B R : Type) [CommRing B] [CommRing R] [IsDomain R] [Algebra B R] [Algebra.FiniteType B R],
  Function.Injective (algebraMap B R) → ∀ h : R, h ≠ 0 → ∃ D : B, D ≠ 0 ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : B →+* Ω), φ D ≠ 0 →
      ∃ ψ : R →+* Ω, ψ h ≠ 0 ∧ ∀ b, ψ (algebraMap B R b) = φ b
def K1 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)), P.IsPrime →
  (∀ r, r ≤ prk P ↔ ∃ j : Fin r → κ, AlgebraicIndependentModIdeal P j) ∧ prk P ≤ Fintype.card κ ∧
  (∀ P', P'.IsPrime → P < P' → prk P' < prk P) ∧
  ∀ h ∉ P, ∀ r, prk P = r + 1 → ∃ P', P'.IsPrime ∧ P < P' ∧ h ∉ P' ∧ prk P' = r
def P1 : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (x : κ → ℂ),
  (IsAlgClosed K → (relOver K x).IsPrime) ∧
  (∀ Q ∈ relOver K x, ∀ k, Q.IsHomogeneous k → Q ∈ Submodule.span ℂ
    {P : MvPolynomial κ ℂ | P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ eval x P = 0}) ∧
  ∀ (r : ℕ) (j : Fin r → κ), AlgebraicIndependentModIdeal (relOver K x) j ↔ AlgebraicIndependent K (x ∘ j)
def ComplexAutomorphismExtension₂ : Prop := ∀ L : Subfield ℂ, Countable L →
  (∀ ι : L →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : L, σ y = ι y) ∧ ∀ r : ℕ, ∃ t : Fin r → ℂ, AlgebraicIndependent L t
def ComplexAutOfAlgIndependent : Prop := ∀ E : Subfield ℂ, Countable E →
  (∀ (r : ℕ) (b t : Fin r → ℂ), AlgebraicIndependent E b → AlgebraicIndependent E t →
    ∃ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) ∧ ∀ i, σ (b i) = t i) ∧
  (∀ x : ℂ, {y | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ E, σ e = e) ∧ y = σ x}.Countable → IsAlgebraic E x) ∧
  ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), x ≠ 0 → (∀ c₀ c, IsAlgebraic E (x c / x c₀)) →
    ∃ (d : ℕ) (σ : Fin d → ℂ ≃+* ℂ), (∀ i, ∀ y ∈ E, σ i y = y) ∧ (∀ i, DegLe E d fun c => σ i (x c)) ∧
      DegLe E d x ∧ ∀ i i', Par (fun c => σ i (x c)) (fun c => σ i' (x c)) → i = i'
def GenericPointExists : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (K : Set ℂ), P.IsPrime → K.Countable →
  ∃ x ∈ zeroLocus ℂ P, ∀ Q : MvPolynomial κ ℂ, (∀ m, Q.coeff m ∈ K) → eval x Q = 0 → Q ∈ P
def RationalSpecialisation : Prop := ∀ s : Finset ℂ, ∃ e : ℕ, ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (c₀ : κ) (d : ℕ)
  (G : MvPolynomial κ ℂ), x c₀ = 1 → DegLe (Subfield.closure (s : Set ℂ)) d x → (∀ m, G.coeff m ∈ Qb) →
    eval x G ≠ 0 → ∃ x' ∈ zeroLocus ℂ (relOver Qb x), eval x' G ≠ 0 ∧ DegLe ⊥ (e * d) x'

def N1 : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)), Noeth X 𝓕 →
  (∀ Y Z, Closed X 𝓕 Y → Closed X 𝓕 Z → Closed X 𝓕 (Y ∩ Z)) ∧
  (∀ W, Closed X 𝓕 W → {Y | Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W) Y}.Finite ∧
    W = ⋃₀ {Y | Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W) Y}) ∧
  (∀ 𝒞 : Set (Set A), 𝒞.Finite → (∀ Y ∈ 𝒞, Closed X 𝓕 Y) → Closed X 𝓕 (⋃₀ 𝒞) ∧
    ∀ W, Subvariety X 𝓕 W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y) ∧
  (∀ W W', W ⊆ W' → dim X 𝓕 W ≤ dim X 𝓕 W') ∧
  ∀ W, Subvariety X 𝓕 W → IsGreatest (chains X 𝓕 W) (dim X 𝓕 W) ∧
    ∀ W', Subvariety X 𝓕 W' → W ⊂ W' → dim X 𝓕 W < dim X 𝓕 W'
def N2 : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (Spc : Set A → Prop),
  Noeth X 𝓕 → Sound0 X 𝓕 Spc → OptFinite X 𝓕 Spc → AtypFinite X 𝓕 Spc
def ZeroSetTransport : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (R : A → A → Prop), ZeroSetCorrespondence X 𝓕 R →
  ZeroSetCorrespondence X 𝓕 (flip R) ∧ ∀ W, Closed X 𝓕 W → Closed X 𝓕 (img R W) ∧ (∀ τ τ', R τ τ' → (τ ∈ W ↔ τ' ∈ img R W)) ∧
    img (flip R) (img R W) = W ∧ (Subvariety X 𝓕 W → Subvariety X 𝓕 (img R W)) ∧
    chains X 𝓕 (img R W) = chains X 𝓕 W
def FiniteOrbitQuotient : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Γ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (Spc Spc' : Set A → Prop), Noeth X 𝓕 →
  (∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ)) →
  (∀ W, Closed X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, Closed X 𝓕 (a γ '' W)) →
  (∀ W, Closed X 𝓕' W ↔ Closed X 𝓕 W ∧ sat a Γ W = W) →
  (∀ S, Spc S → ∀ γ ∈ Γ, Spc (a γ '' S)) → (∀ S', Spc' S' ↔ ∃ S, Spc S ∧ S' = sat a Γ S) → Sound0 X 𝓕 Spc →
  Noeth X 𝓕' ∧ (∀ W, Subvariety X 𝓕 W → Subvariety X 𝓕' (sat a Γ W)) ∧ chains X 𝓕' X = chains X 𝓕 X ∧
    Sound0 X 𝓕' Spc' ∧ (OptFinite X 𝓕 Spc → OptFinite X 𝓕' Spc')

def K2 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, Model X θ 𝒯 →
  (∀ Y ⊆ X, Y.Nonempty → (∀ f ∈ fm θ, ∀ f' ∈ fm θ, (∀ τ ∈ Y, f τ * f' τ = 0) →
      (∀ τ ∈ Y, f τ = 0) ∨ ∀ τ ∈ Y, f' τ = 0) →
    Subvariety X (fm θ) {τ ∈ X | ∀ f ∈ fm θ, (∀ y ∈ Y, f y = 0) → f τ = 0}) ∧ ∀ c₀,
  (∀ W, Subvariety X (fm θ) W → (∃ τ ∈ W, θ τ c₀ ≠ 0) → (aff θ c₀ W).IsPrime ∧ hz X θ (aff θ c₀ W) = W ∧
    ∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ aff θ c₀ W) ∧
  ∀ P : Ideal (MvPolynomial κ ℂ), aff θ c₀ X ≤ P →
    (∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) → ∃ τ ∈ hz X θ P, θ τ c₀ ≠ 0 ∧ rat θ c₀ τ = x) ∧
    (P.IsPrime → (∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ P) →
      Subvariety X (fm θ) (hz X θ P) ∧ aff θ c₀ (hz X θ P) = P)
def KrullDimensionRank : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, Model X θ 𝒯 → Noeth X (fm θ) ∧
  ∀ W c₀, Subvariety X (fm θ) W → (∃ τ ∈ W, θ τ c₀ ≠ 0) → dim X (fm θ) W = prk (aff θ c₀ W)
def K3 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ),
  (∀ W, Closed X (fm θ) W → (∃ s : Finset ℂ, Closed X (formsOver θ (Subfield.closure (s : Set ℂ))) W) ∧
    (∀ K, DefOver θ K W → Closed X (formsOver θ K) W) ∧
    ∀ E : Finset A, (∀ τ ∈ E, τ ∈ X ∧ τ ∉ W) → ∃ f ∈ fm θ, (∀ τ ∈ W, f τ = 0) ∧ ∀ τ ∈ E, f τ ≠ 0) ∧
  ∀ (K : Subfield ℂ) (W Y : Set A), Y ⊆ W → (∀ τ ∈ Y, θ τ ≠ 0 ∧ ∀ c₀ c, rat θ c₀ τ c ∈ K) →
    (∀ f ∈ fm θ, (∀ τ ∈ Y, f τ = 0) → ∀ τ ∈ W, f τ = 0) → DefOver θ K W
def P2 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, Model X θ 𝒯 →
  (∀ (W : Set A) (K : Set ℂ), Subvariety X (fm θ) W → K.Countable → ∃ p ∈ W, W ⊆ loc X θ K p) ∧
  (DefOver θ Qb X → ∀ K : Subfield ℂ, IsAlgClosed K → ∀ p ∈ X, Subvariety X (fm θ) (loc X θ K p) ∧
    ∀ c₀, θ p c₀ ≠ 0 → aff θ c₀ (loc X θ K p) = relOver K (rat θ c₀ p) ∧
      ∀ r, r ≤ dim X (fm θ) (loc X θ K p) ↔ ∃ j : Fin r → κ, AlgebraicIndependent K (rat θ c₀ p ∘ j))
def P3 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 Spc sp Cx ζ,
  Model X θ 𝒯 → Spec X θ Spc sp Cx ζ → Sound0 X (fm θ) Spc ∧
  (∀ K : Subfield ℂ, IsAlgClosed K → ∀ p ∈ X, loc X θ K p ⊆ sp p ∧ ∀ W, p ∈ W → W ⊆ loc X θ K p →
    defect X (fm θ) Spc W = dim X (fm θ) (sp p) - dim X (fm θ) W) ∧
  ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ZeroSetCorrespondence X (fm θ) (Conj X θ σ) ∧ ∀ p p', Conj X θ σ p p' →
    dim X (fm θ) (sp p') = dim X (fm θ) (sp p) ∧ ∀ K : Set ℂ, (∀ y ∈ K, σ y = y) →
      loc X θ K p' = loc X θ K p ∧ ∀ V, Closed X (formsOver θ K) V →
        (p ∈ V ↔ p' ∈ V) ∧ (Jump X θ sp V p' → Jump X θ sp V p)
def P4 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 Spc sp Cx ζ,
  Model X θ 𝒯 → Spec X θ Spc sp Cx ζ → ComplexityBoundOver X θ sp Cx ⊥ →
    ∀ s : Finset ℂ, ComplexityBoundOver X θ sp Cx (Subfield.closure (s : Set ℂ))
def P5 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 Spc sp Cx ζ,
  Model X θ 𝒯 → Spec X θ Spc sp Cx ζ → Orbit X θ sp Cx → ∀ E : Subfield ℂ, Countable E → ζ ∈ E →
  ComplexityBoundOver X θ sp Cx E → ∀ V, Closed X (formsOver θ E) V →
    {S | ∃ p ∈ V, (∀ c₀ c, IsAlgebraic E (rat θ c₀ p c)) ∧ ¬ Jump X θ sp V p ∧ S = sp p}.Finite
def P6 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 Spc sp Cx ζ,
  Model X θ 𝒯 → Spec X θ Spc sp Cx ζ → ∀ K : Subfield ℂ, Countable K → IsAlgClosed K →
  ∀ V, Closed X (formsOver θ K) V → ∀ p ∈ X, Optimal X (fm θ) Spc V (loc X θ K p) →
  ∀ (c₀ : κ) (j : Fin (dim X (fm θ) (loc X θ K p)) → κ), θ p c₀ ≠ 0 → AlgebraicIndependent K (rat θ c₀ p ∘ j) →
    ¬ Jump X θ sp {τ ∈ V | ∀ i, θ τ (j i) = rat θ c₀ p (j i) * θ τ c₀} p
def FormalFinitenessTheorem : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 Spc sp Cx ζ,
  Model X θ 𝒯 → Spec X θ Spc sp Cx ζ → ComplexityBoundOver X θ sp Cx ⊥ → Orbit X θ sp Cx → OptFinite X (fm θ) Spc
end F

end SiegelZilberPink
