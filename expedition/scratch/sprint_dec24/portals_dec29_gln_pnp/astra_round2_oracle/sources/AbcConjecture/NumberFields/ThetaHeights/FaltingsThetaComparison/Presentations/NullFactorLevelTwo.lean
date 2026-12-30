module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NullFactorSquare

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

def thetaNullSign (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : ℂ :=
  if ((γ.toBlocks₂₂.det : ℤ) : ZMod 4) = 1 then 1 else -1

def LevelTwoGenerator (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ = fromBlocks 1 (2 • B) 0 1) ∨
    (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ = fromBlocks 1 0 (2 • B) 1) ∨
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ CongruentOne 2 U ∧
      γ = fromBlocks U 0 0 (U⁻¹)ᵀ

def LevelTwoGenerators : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    CongruentOne 2 γ → γ ∈ Submonoid.closure {δ | LevelTwoGenerator δ}

def ThetaNullFactorTranslationValue : Prop :=
  ∀ (g : ℕ) (B : Matrix (Fin g) (Fin g) ℤ), B.IsSymm →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧ ∃ s : ℂ,
      IsThetaNullFactor (fromBlocks 1 (2 • B) 0 1) τ s ∧
        s ^ 2 = (siegelActionDenom (fromBlocks 1 (2 • B) 0 1) τ).det

def ThetaNullFactorLowerValue : Prop :=
  ∀ (g : ℕ) (B : Matrix (Fin g) (Fin g) ℤ), B.IsSymm →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧ ∃ s : ℂ,
      IsThetaNullFactor (fromBlocks 1 0 (2 • B) 1) τ s ∧
        s ^ 2 = (siegelActionDenom (fromBlocks 1 0 (2 • B) 1) τ).det

def ThetaNullFactorUnimodularValue : Prop :=
  ∀ (g : ℕ) (U : Matrix (Fin g) (Fin g) ℤ), IsUnit U.det → CongruentOne 2 U →
    ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧ ∃ s : ℂ,
      IsThetaNullFactor (fromBlocks U 0 0 (U⁻¹)ᵀ) τ s ∧
        s ^ 2 = (U.det : ℂ) * (siegelActionDenom (fromBlocks U 0 0 (U⁻¹)ᵀ) τ).det

def ThetaNullFactorValueOf : Prop :=
  ThetaNullFactorConstant → ThetaNullFactorCocycle → LevelTwoGenerators →
    ThetaNullFactorTranslationValue → ThetaNullFactorLowerValue →
      ThetaNullFactorUnimodularValue → ThetaNullFactorValue

end AbcNumberFields.ThetaHeights
