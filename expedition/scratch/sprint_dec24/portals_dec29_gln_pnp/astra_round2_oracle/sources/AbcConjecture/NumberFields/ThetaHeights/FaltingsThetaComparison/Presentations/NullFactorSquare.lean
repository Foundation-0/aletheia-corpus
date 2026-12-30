module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NullSquare

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

def IsThetaNullFactor (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) : Prop :=
  ∀ z : Fin g → ℂ,
    thetaSeries (siegelAction γ τ) 0 0 ((siegelActionDenom γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
          (siegelActionDenom γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * thetaSeries τ 0 0 z

def ThetaNullFactorSquare : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → CongruentOne K γ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ s : ℂ, IsThetaNullFactor γ τ s →
        s ^ 2 = (siegelActionDenom γ τ).det

def ThetaNullFactorConstant : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
    γ ∈ symplecticGroup (Fin g) ℤ → CongruentOne 2 γ → ∃ c : ℂ,
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ s : ℂ, IsThetaNullFactor γ τ s →
        s ^ 2 = c * (siegelActionDenom γ τ).det

def ThetaNullFactorValue : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → CongruentOne K γ →
      ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧ ∃ s : ℂ, IsThetaNullFactor γ τ s ∧
        s ^ 2 = (siegelActionDenom γ τ).det

def ThetaNullFactorCocycle : Prop :=
  ∀ (g : ℕ) (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
    γ₁ ∈ symplecticGroup (Fin g) ℤ → γ₂ ∈ symplecticGroup (Fin g) ℤ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ s₁ s₂ : ℂ,
        IsThetaNullFactor γ₁ (siegelAction γ₂ τ) s₁ → IsThetaNullFactor γ₂ τ s₂ →
          IsThetaNullFactor (γ₁ * γ₂) τ (s₁ * s₂)

def ThetaNullFactorSquareOf : Prop :=
  ThetaNullFactorConstant → ThetaNullFactorValue → ThetaNullFactorSquare

end AbcNumberFields.ThetaHeights
