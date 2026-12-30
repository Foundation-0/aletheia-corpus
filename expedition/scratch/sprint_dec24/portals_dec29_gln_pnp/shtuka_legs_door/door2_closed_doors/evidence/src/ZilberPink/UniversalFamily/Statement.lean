import Mathlib
import ZilberPink.Siegel.Statement

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1
open Matrix Complex SiegelZilberPink
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (Spc : Set A → Prop)

def Closed (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}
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
def hull (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}
def ZP (R : A → A → Prop) (N : ℕ) : Prop :=
  ((∀ p ∈ X, Subvariety X 𝓕 (hull R {p})) ∧ (∀ W, Closed X 𝓕 W → hull R W = W) ∧
    (∀ S, Spc S → Subvariety X 𝓕 S) ∧ IsGreatest (chains X 𝓕 X) N ∧
    ∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | Spc S ∧ W ⊆ S} S) ∧
  OptFinite X 𝓕 Spc ∧ AtypFinite X 𝓕 Spc
end

def ee (t : ℂ) : ℂ := exp (2 * Real.pi * I * t)
variable {g n r : ℕ}

abbrev UPt (g n : ℕ) := Pt g × (Fin g → ℂ) × (Fin n → ℂ)
def univ (g n : ℕ) : Set (UPt g n) := {p | p.1 ∈ siegel g ∧ ∀ j, p.2.2 j ≠ 0}
def per (τ : Pt g) (v : Fin g ⊕ Fin g → ℝ) : Fin g → ℂ := fromCols (1 : Pt g) (-τ) *ᵥ fun i => (v i : ℂ)
def universalFamilyDef6 (γ : Mat g ℤ) (τ : Pt g) (z : Fin g → ℂ) : Fin g → ℂ := ((den γ τ)⁻¹)ᵀ *ᵥ z
def UEq (Γ : Subgroup (Sp g)) (p q : UPt g n) : Prop :=
  ∃ γ ∈ Γ, ∃ l : Fin g ⊕ Fin g → ℤ,
    q = (act γ.1 p.1, universalFamilyDef6 γ.1 p.1 (p.2.1 + per p.1 fun i => (l i : ℝ)), p.2.2)

structure IsJacobi (Γ : Subgroup (Sp g)) (k m : ℕ) (f : Pt g → (Fin g → ℂ) → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
    {p | Matrix.of p.1 ∈ siegel g}
  inv : ∀ γ ∈ Γ, ∀ τ ∈ siegel g, ∀ z, f (act γ.1 τ) (universalFamilyDef6 γ.1 τ z) = (den γ.1 τ).det ^ k *
    ee (m * (z ⬝ᵥ ((den γ.1 τ)⁻¹ * (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) *ᵥ z)) * f τ z
  ell : ∀ τ ∈ siegel g, ∀ z, ∀ a b : Fin g → ℤ,
    f τ (z + τ *ᵥ (fun i => (a i : ℂ)) + fun i => (b i : ℂ)) =
      ee (-(m * ((fun i => (a i : ℂ)) ⬝ᵥ (τ *ᵥ (fun i => (a i : ℂ)) + (2 : ℂ) • z)))) * f τ z
  bdd : ∀ (γ : Sp g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ siegel g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ∀ z : Fin g → ℂ,
      ‖f (act γ.1 τ) z‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k * Real.exp (2 * Real.pi * m *
        ((fun i => (z i).im) ⬝ᵥ ((act γ.1 τ).map im)⁻¹ *ᵥ fun i => (z i).im))

def uForms (Γ : Subgroup (Sp g)) (n : ℕ) : Set (UPt g n → ℂ) :=
  {F | ∃ (k m : ℕ) (s : Finset (Fin n → ℕ)) (f : (Fin n → ℕ) → Pt g → (Fin g → ℂ) → ℂ),
    (∀ α ∈ s, IsJacobi Γ k m (f α)) ∧ F = fun p => ∑ α ∈ s, f α p.1 p.2.1 * ∏ j, p.2.2 j ^ α j}

def spanOver (K : Type) [Field K] {ι : Type} (B : Set (ι → ℚ)) : Submodule K (ι → K) :=
  Submodule.span K ((fun b i => (b i : K)) '' B)

def USpecial (Γ : Subgroup (Sp g)) (S : Set (UPt g n)) : Prop :=
  ∃ (𝔥 : LieSubalgebra ℚ (Mat g ℚ)) (B : Submodule ℚ (Fin g ⊕ Fin g → ℚ)) (v₀ : Fin g ⊕ Fin g → ℚ)
    (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ), (domain 𝔥).Nonempty ∧ (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧
      S = hull (UEq Γ) {p | p.1 ∈ domain 𝔥 ∧
        (∃ v ∈ spanOver ℝ (B : Set (Fin g ⊕ Fin g → ℚ)), p.2.1 = per p.1 fun i => (v₀ i : ℝ) + v i) ∧
        ∃ w ∈ spanOver ℂ (L : Set (Fin n → ℚ)), p.2.2 = fun j => ee ((w₀ j : ℂ) + w j)}

def ZilberPinkUniv : Prop :=
  ∀ (g n : ℕ) (Γ : Subgroup (Sp g)), Congruence Γ →
    ZP (univ g n) (uForms Γ n) (USpecial Γ) (UEq Γ) (g * (g + 1) / 2 + g + n)

def mixed (g r : ℕ) : Set (Pt (g + r)) :=
  {T | T.IsSymm ∧ T.submatrix (Fin.castAdd r) (Fin.castAdd r) ∈ siegel g}
def low (R : Type) [Zero R] [One R] (g : ℕ) (j : Fin r) : Fin (g + r) ⊕ Fin (g + r) → R :=
  Pi.single (.inl (Fin.natAdd g j)) 1
def InP (γ : Sp (g + r)) : Prop := ∀ j, γ.1 *ᵥ low ℤ g j = low ℤ g j
def corner (g : ℕ) (S : Pt r) : Pt (g + r) := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)

structure IsMixedForm (Γ : Subgroup (Sp (g + r))) (k : ℕ) (μ : Matrix (Fin r) (Fin r) ℚ)
    (f : Pt (g + r) → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T))
    {T | Matrix.of T ∈ mixed g r}
  inv : ∀ γ ∈ Γ, ∀ T ∈ mixed g r, f (act γ.1 T) = (den γ.1 T).det ^ k * f T
  index : ∀ T ∈ mixed g r, ∀ S : Pt r, S.IsSymm →
    f (T + corner g S) = ee (μ.map (Rat.cast : ℚ → ℂ) * S).trace * f T
  bdd : ∀ γ : Sp (g + r), InP γ → ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ T ∈ mixed g r,
    (T.map im - c • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef →
      ‖f (act γ.1 T)‖ ≤ C * ‖(den γ.1 T).det‖ ^ k

def mForms (Γ : Subgroup (Sp (g + r))) : Set (Pt (g + r) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Matrix (Fin r) (Fin r) ℚ)) (f : Matrix (Fin r) (Fin r) ℚ → Pt (g + r) → ℂ),
    (∀ μ ∈ s, IsMixedForm Γ k μ (f μ)) ∧ F = ∑ μ ∈ s, f μ}

def IsGrading (T : Pt (g + r)) (J : Mat (g + r) ℂ) : Prop :=
  J * fromRows T (1 : Pt (g + r)) = I • fromRows T (1 : Pt (g + r)) ∧
  (∀ i : Fin g, J *ᵥ star (fun a => fromRows T (1 : Pt (g + r)) a (Fin.castAdd r i)) =
    -I • star (fun a => fromRows T (1 : Pt (g + r)) a (Fin.castAdd r i))) ∧
  ∀ j, J *ᵥ low ℂ g j = -I • low ℂ g j

def mDomain (𝔥 : LieSubalgebra ℚ (Mat (g + r) ℚ)) : Set (Pt (g + r)) :=
  {T ∈ mixed g r | ∃ J ∈ Submodule.span ℂ ((fun A : Mat (g + r) ℚ => A.map (Rat.cast : ℚ → ℂ)) ''
    (𝔥 : Set (Mat (g + r) ℚ))), IsGrading T J}

def MEq (Γ : Subgroup (Sp (g + r))) (T T' : Pt (g + r)) : Prop := ∃ γ ∈ Γ, T' = act γ.1 T
def MSpecial (Γ : Subgroup (Sp (g + r))) (S : Set (Pt (g + r))) : Prop :=
  ∃ 𝔥, (mDomain 𝔥).Nonempty ∧ S = hull (MEq Γ) (mDomain 𝔥)
def MCongruence (Γ : Subgroup (Sp (g + r))) : Prop :=
  (∀ γ ∈ Γ, InP γ) ∧ ∃ N : ℕ, 0 < N ∧ ∀ γ : Sp (g + r), InP γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

def ZilberPinkMixed : Prop :=
  ∀ (g r : ℕ) (Γ : Subgroup (Sp (g + r))), MCongruence Γ →
    ZP (mixed g r) (mForms Γ) (MSpecial Γ) (MEq Γ) ((g + r) * (g + r + 1) / 2)

end HypothesesPart1
