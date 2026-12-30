module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.CommonFactor
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Transformation.ComplexCharacteristics

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

def ThetaNullSquareCongruence : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
    γ ∈ symplecticGroup (Fin g) ℤ → CongruentOne K γ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z : Fin g → ℂ,
        thetaSeries (siegelAction γ τ) 0 0 ((siegelActionDenom γ τ)⁻¹ᵀ *ᵥ z) ^ 2 =
          (siegelActionDenom γ τ).det *
            exp (2 * Real.pi * I * (z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
              (siegelActionDenom γ τ)⁻¹ᵀ) *ᵥ z)) *
            thetaSeries τ 0 0 z ^ 2

end AbcNumberFields.ThetaHeights
