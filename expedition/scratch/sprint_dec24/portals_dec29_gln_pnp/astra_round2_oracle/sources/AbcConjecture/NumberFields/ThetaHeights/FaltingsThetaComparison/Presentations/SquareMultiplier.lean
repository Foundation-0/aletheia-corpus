module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Rationality
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.ProportionalThetaConstants

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix

def ThetaSquareMultiplierTrivial : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      CongruentOne M γ → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        ∀ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ),
          (∀ z c, thetaFunction M (siegelAction γ τ) (A *ᵥ z) c = h z * thetaFunction M τ z c) →
            h 0 ^ 2 * A.det = 1

end AbcNumberFields.ThetaHeights
