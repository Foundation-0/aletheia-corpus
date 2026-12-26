/- Reading edition
Defines bounded covering, vanishing and curve-orbit statements for special subvarieties in
a Siegel quotient, and packages them into explicit uniform bound hypotheses with chosen
constants.
-/

import P.AdditionalResults.E.ExplicitOptimalSubvarietyBounds

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.Y
open Siegel2 MvPolynomial
variable {g : ℕ} (Γ : Subgroup (SubFamily g)) (K : IntermediateField ℚ ℂ) (M : ℕ) (ω ω' : ℝ) (V : Set (CoordinateFamily g))

def FiniteOptimalCover : Prop := ∃ 𝒬 : Finset (Set (CoordinateFamily g)), (𝒬.card : ℝ) ≤ ω ∧
  (∀ Q ∈ 𝒬, IsSpecialSet Γ Q ∧ Q ⊆ V ∧ HasBoundedThetaRelations K M (dim (forms2 Γ) Q) ω Q ∧ ComplexityAtMost2 Γ ω' Q) ∧
    ∀ S, IsSpecialSet Γ S → S ⊆ V → ∃ Q ∈ 𝒬, S ⊆ Q

def AuxiliaryPolynomialExists3 : Prop := Subvariety2 (forms2 Γ) V → ∀ S, IsLeast {S | IsSpecialSet Γ S ∧ V ⊆ S} S →
  ∃ (k : ℕ) (P : MvPolynomial (LayeredIndex g M) ℂ), (k : ℝ) ≤ ω ^ 2 ∧ CoordDual K k P ∧ (∃ τ ∈ V, eval (thetaConstantAtLevel M τ) P ≠ 0) ∧
    ∀ T, IsSpecialSet Γ T → T ⊆ S → dim (forms2 Γ) V + dim (forms2 Γ) T < dim (forms2 Γ) S → ∀ τ ∈ V ∩ T, eval (thetaConstantAtLevel M τ) P = 0

def CurveOrbitFiniteness : Prop := Subvariety2 (forms2 Γ) V → dim (forms2 Γ) V = 1 → ∀ S, IsLeast {S | IsSpecialSet Γ S ∧ V ⊆ S} S →
  ∃ F : Finset (CoordinateFamily g), (F.card : ℝ) ≤ ω ∧ ↑F ⊆ V ∧ ∀ T, IsSpecialSet Γ T → T ⊆ S → dim (forms2 Γ) T + 2 ≤ dim (forms2 Γ) S →
    ∀ τ ∈ V ∩ T, (∃ τ₀ ∈ F, ∃ γ ∈ Γ, τ = act2 γ.1 τ₀) ∧ BoundedAlgebraicDegree K.toSubfield M (⌊ω⌋₊ ^ M ^ (2 * g)) τ ∧
      ∃ T₀, IsLeast {T₀ | IsSpecialSet Γ T₀ ∧ τ ∈ T₀} T₀ ∧ ComplexityAtMost2 Γ ω' T₀

def UniformZilberPinkBounds (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (SubFamily g), (∀ γ : SubFamily g, CongruentMod M γ.1 1 → γ ∈ Γ) → ∀ V, Closed2 (forms2 Γ) V →
    ∀ δ D e K, 0 < e → FinitelyGeneratedOfDegree2 D K → IsCutOutByThetaEquations K M δ V → ∀ ω ω' : ℝ, ω = C δ e * (D : ℝ) ^ (1 / (e : ℝ)) → ω' = (C δ 1 * D : ℝ) ^ κ →
      FiniteOptimalCover Γ K M ω ω' V ∧ AuxiliaryPolynomialExists3 Γ K M ω V ∧ CurveOrbitFiniteness Γ K M ω ω' V

def Uniform3 : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∃ C κ, UniformZilberPinkBounds g M C κ
def CombinedExplicitBoundsForm : Prop := ∀ g M, 0 < M → level2 g ∣ M → UniformZilberPinkBounds g M (SampleDomain g M) (ackermannBound2 M)

def MinimalSpecialSetComplexityBound : Prop := ∀ g M, 0 < M → level2 g ∣ M → ∀ Γ : Subgroup (SubFamily g), (∀ γ : SubFamily g, CongruentMod M γ.1 1 → γ ∈ Γ) →
  ∀ d : ℕ, ∀ τ ∈ siegelProof g, BoundedAlgebraicDegree ⊥ M d τ →
    ∃ S, IsLeast {S | IsSpecialSet Γ S ∧ τ ∈ S} S ∧ ComplexityAtMost2 Γ ((ackermannBound2 M * d : ℝ) ^ ackermannBound2 M) S

end GrowthBounds.Y
