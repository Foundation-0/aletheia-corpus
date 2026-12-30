module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Conjugate

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

def ThetaMapInjectiveTwo : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), Siegel τ →
    ThetaProportional 2 τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (2 : ℂ) • latticePoint τ p q

def ThetaMapInjectiveEven : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), 0 < N → 2 ∣ N → Siegel τ →
    ThetaProportional N τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (N : ℂ) • latticePoint τ p q

def ThetaMapInjectiveOfLevelTwo : Prop :=
  ThetaMapInjectiveTwo → ThetaVectorNonzeroEven → ThetaMapInjectiveEven

end AbcNumberFields.ThetaHeights
