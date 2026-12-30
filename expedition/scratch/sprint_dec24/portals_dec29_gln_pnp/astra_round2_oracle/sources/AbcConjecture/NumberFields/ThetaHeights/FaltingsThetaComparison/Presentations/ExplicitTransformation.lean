module

public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.LocalParameters

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix

def ThetaCongruenceTransformationExplicit : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      CongruentOne (M * N) γ →
      ∃ (ε : Characteristic g M → ℂ) (A : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
        (h : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ),
        (∀ c c', SameClass M N c c' → ε c = ε c') ∧ ContinuousOn A {τ | Siegel τ} ∧
        ContinuousOn h {x | Siegel x.1} ∧
        ∀ τ, Siegel τ → ∀ z, h (τ, z) ≠ 0 ∧
          ∀ c, thetaFunction M (siegelAction γ τ) (A τ *ᵥ z) c =
            h (τ, z) * ε c * thetaFunction M τ z c

def BiconeLimitEquivalentOf : Prop :=
  ThetaNullsGiveTorsionValues → TorsionValuesGiveImage → TorusMapLift → LiftPeriodic →
    TorusMapAffine → ThetaMapInjective → AffineTorusMapSymplectic →
    ThetaCongruenceTransformationExplicit → NullClassNonzero → BiconeLimitEquivalent

end AbcNumberFields.ThetaHeights
