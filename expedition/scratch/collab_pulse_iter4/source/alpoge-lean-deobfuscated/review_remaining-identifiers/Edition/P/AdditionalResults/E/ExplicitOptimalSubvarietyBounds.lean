/- Reading edition
Defines uniform bounds for optimal subvarieties using homogeneous theta equations and Lie
algebra complexity, then derives the uniform statement from explicit tower bounds.
-/

import P.Siegel.S.SiegelThetaAndLieDomainFoundations

set_option autoImplicit false
noncomputable section
namespace GrowthBounds
open Siegel2 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def slotDegree : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ slotDegree k x

def CoordDual {κ : Type} (K : Set ℂ) (δ : ℕ) (P : MvPolynomial κ ℂ) : Prop :=
  (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, P.coeff m ∈ K

def IsCutOutByThetaEquations (K : Set ℂ) (M δ : ℕ) (V : Set (CoordinateFamily g)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (LayeredIndex g M) ℂ), (∀ P ∈ 𝒢, CoordDual K δ P) ∧
    V = {τ ∈ siegelProof g | ∀ P ∈ 𝒢, eval (thetaConstantAtLevel M τ) P = 0}

def HasBoundedThetaRelations (K : Set ℂ) (M w : ℕ) (ω : ℝ) (W : Set (CoordinateFamily g)) : Prop :=
  ∀ c : Fin (w + 2) → LayeredIndex g M, ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ CoordDual K e P ∧
    ∀ τ ∈ W, eval (thetaConstantAtLevel M τ ∘ c) P = 0

def FinitelyGeneratedOfDegree2 (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def ComplexityAtMost2 (Γ : Subgroup (SubFamily g)) (ω : ℝ) (S : Set (CoordinateFamily g)) : Prop :=
  ∃ (γ : SubFamily g) (𝔥 : Lie g), S = orbitSet Γ (act2 γ.1 '' domain2 𝔥) ∧
    ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : MatrixFamily g ℤ, B = intToRat Z ∧ ∀ i j, (|Z i j| : ℝ) ≤ ω}

def FewOptimal2 (Γ : Subgroup (SubFamily g)) (K : Set ℂ) (M : ℕ) (ω ω' : ℝ) (V : Set (CoordinateFamily g)) : Prop :=
  {W | Optimal2 (forms2 Γ) Γ V W}.Finite ∧ ({W | Optimal2 (forms2 Γ) Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Optimal2 (forms2 Γ) Γ V W → HasBoundedThetaRelations K M (dim (forms2 Γ) W) ω W ∧
      ∃ S, IsLeast {S | IsSpecialSet Γ S ∧ W ⊆ S} S ∧ ComplexityAtMost2 Γ ω' S

def UniformCoordinateBounds (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (SubFamily g), (∀ γ : SubFamily g, CongruentMod M γ.1 1 → γ ∈ Γ) → ∀ V, Closed2 (forms2 Γ) V →
    (∃ δ D K, FinitelyGeneratedOfDegree2 D K ∧ IsCutOutByThetaEquations K M δ V) ∧
    ∀ δ D e K, 0 < e → FinitelyGeneratedOfDegree2 D K → IsCutOutByThetaEquations K M δ V →
      FewOptimal2 Γ K M (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def Uniform3 : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∃ C κ, UniformCoordinateBounds g M C κ

def level2 (g : ℕ) : ℕ := (ack 5 (g + 99)).factorial
def ackermannBound2 (M : ℕ) : ℕ := ack 5 (M + 999)
def SampleDomain (g M δ e : ℕ) : ℕ := slotDegree (16 * g ^ 4 + 40) (δ + e + ackermannBound2 M)

def CombinedExplicitBoundsForm : Prop := ∀ g M, 0 < M → level2 g ∣ M → UniformCoordinateBounds g M (SampleDomain g M) (ackermannBound2 M)

theorem CombinedExplicitBoundsForm.uniform_coordinate_bounds (h : CombinedExplicitBoundsForm) : Uniform3 := fun g =>
  ⟨level2 g, Nat.factorial_pos _, fun M h₀ h₁ => ⟨_, _, h g M h₀ h₁⟩⟩

end GrowthBounds
