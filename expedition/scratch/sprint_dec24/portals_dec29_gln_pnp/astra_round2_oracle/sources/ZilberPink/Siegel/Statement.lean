import Mathlib

noncomputable section
namespace SiegelZilberPink
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev Pt (g : ℕ) := Matrix (Fin g) (Fin g) ℂ
abbrev Mat (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R
abbrev Sp (g : ℕ) := symplecticGroup (Fin g) ℤ

variable {g : ℕ}

def siegel (g : ℕ) : Set (Pt g) := {τ | τ.IsSymm ∧ (τ.map im).PosDef}

def den (γ : Mat g ℤ) (τ : Pt g) : Pt g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def act (γ : Mat g ℤ) (τ : Pt g) : Pt g :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (den γ τ)⁻¹

structure IsForm (Γ : Subgroup (Sp g)) (k : ℕ) (f : Pt g → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ siegel g}
  inv : ∀ γ ∈ Γ, ∀ τ ∈ siegel g, f (act γ.1 τ) = (den γ.1 τ).det ^ k * f τ
  bdd : ∀ (γ : Sp g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ siegel g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef →
      ‖f (act γ.1 τ)‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k

def forms (Γ : Subgroup (Sp g)) : Set (Pt g → ℂ) := {f | ∃ k, IsForm Γ k f}

section
variable (𝓕 : Set (Pt g → ℂ)) (Γ : Subgroup (Sp g))

def Closed (W : Set (Pt g)) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ siegel g | ∀ f ∈ T, f τ = 0}

def Subvariety (W : Set (Pt g)) : Prop :=
  Closed 𝓕 W ∧ W.Nonempty ∧ ∀ A B, Closed 𝓕 A → Closed 𝓕 B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def chains (W : Set (Pt g)) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set (Pt g), StrictMono c ∧ ∀ i, Subvariety 𝓕 (c i) ∧ c i ⊆ W}

def dim (W : Set (Pt g)) : ℕ := sSup (chains 𝓕 W)

def IsComplexStructureOf (τ : Pt g) (J : Mat g ℝ) : Prop :=
  J.map ofReal * fromRows τ (1 : Pt g) = I • fromRows τ (1 : Pt g)

def realSpan (U : Set (Mat g ℚ)) : Submodule ℝ (Mat g ℝ) :=
  Submodule.span ℝ ((fun A : Mat g ℚ => A.map (Rat.cast : ℚ → ℝ)) '' U)

def domain (𝔥 : LieSubalgebra ℚ (Mat g ℚ)) : Set (Pt g) :=
  {τ ∈ siegel g | ∃ J ∈ realSpan (𝔥 : Set (Mat g ℚ)), IsComplexStructureOf τ J}

def Special (S : Set (Pt g)) : Prop :=
  ∃ 𝔥, (domain 𝔥).Nonempty ∧ S = {τ | ∃ γ ∈ Γ, ∃ τ' ∈ domain 𝔥, τ = act γ.1 τ'}

def defect (W : Set (Pt g)) : ℤ :=
  (sInf {n | ∃ S, Special Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} : ℕ) - (dim 𝓕 W : ℤ)

def Optimal (V W : Set (Pt g)) : Prop :=
  Subvariety 𝓕 W ∧ W ⊆ V ∧
    ∀ W', Subvariety 𝓕 W' → W ⊂ W' → W' ⊆ V → defect 𝓕 Γ W < defect 𝓕 Γ W'

def Atypical (S V W : Set (Pt g)) : Prop :=
  ∃ T, Special Γ T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim 𝓕 V + dim 𝓕 T < dim 𝓕 W + dim 𝓕 S

def OptFinite : Prop := ∀ V, Subvariety 𝓕 V → {W | Optimal 𝓕 Γ V W}.Finite

def AtypFinite : Prop :=
  ∀ S V, Special Γ S → Subvariety 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set (Pt g)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical 𝓕 Γ S V Q) ∧ ∀ W, Atypical 𝓕 Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def Sound : Prop :=
  (∀ τ ∈ siegel g, Subvariety 𝓕 {τ' | ∃ γ ∈ Γ, τ' = act γ.1 τ}) ∧
  (∀ S, Special Γ S → Subvariety 𝓕 S) ∧
  IsGreatest (chains 𝓕 (siegel g)) (g * (g + 1) / 2) ∧
  ∀ W, Subvariety 𝓕 W → ∃ S, IsLeast {S | Special Γ S ∧ W ⊆ S} S

end

def Congruence (Γ : Subgroup (Sp g)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ γ : Sp g, (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

def ZilberPink : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (Sp g)), Congruence Γ →
    Sound (forms Γ) Γ ∧ OptFinite (forms Γ) Γ ∧ AtypFinite (forms Γ) Γ

def ZilberPinkCurves : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (Sp g)), Congruence Γ → Sound (forms Γ) Γ ∧
    ∀ V, Subvariety (forms Γ) V → dim (forms Γ) V = 1 → {W | Optimal (forms Γ) Γ V W}.Finite

end SiegelZilberPink
