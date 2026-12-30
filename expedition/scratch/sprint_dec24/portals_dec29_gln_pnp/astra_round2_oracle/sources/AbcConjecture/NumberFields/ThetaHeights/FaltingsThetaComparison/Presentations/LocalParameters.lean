module

public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.ChartCovers
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.ProportionalThetaConstants

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

def BiconeScalarsNonzeroNear : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ),
    (∃ c, thetaConstant M τ c ≠ 0) → (∃ c, thetaFunction M τ z₀ c ≠ 0) →
      ∃ O ∈ nhds (biconeValue M τ z₀), ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
        (s r : ℂ), biconeScaled M τ' z s r ∈ O → s ≠ 0 ∧ r ≠ 0

def BiconeScaledContinuousOn : Prop :=
  ∀ g M : ℕ, ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
    biconeScaled M p.1 p.2.1 p.2.2.1 p.2.2.2) {p | Siegel p.1}

def BiconeParametersBounded : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ →
      (∃ c, thetaFunction M τ z₀ c ≠ 0) →
      ∃ K : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ), IsCompact K ∧
        (∀ p ∈ K, Siegel p.1) ∧ ∃ O ∈ nhds (biconeValue M τ z₀),
          ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), Siegel τ' →
            biconeScaled M τ' z s r ∈ O →
            ∃ p ∈ K, biconeScaled M p.1 p.2.1 p.2.2.1 p.2.2.2 = biconeScaled M τ' z s r

def BiconeLimitEquivalent : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ →
      (∃ c, thetaFunction M τ z₀ c ≠ 0) →
      ∀ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ, Siegel p.1 →
        biconeScaled M p.1 p.2.1 p.2.2.1 p.2.2.2 = biconeValue M τ z₀ →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ q in nhds p, Siegel q.1 →
          ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), Siegel τ'' ∧
            biconeScaled M τ'' z' s' r' = biconeScaled M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
            (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
            ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def BiconeParametersNearOfPieces : Prop :=
  BiconeScaledContinuousOn → BiconeParametersBounded → BiconeLimitEquivalent →
    BiconeParametersNear

def BiconeParametersNearOf : Prop :=
  SiegelReduction → ProportionalThetaNullsSameImage → ThetaMapInjective → BiconeParametersNear

end AbcNumberFields.ThetaHeights
