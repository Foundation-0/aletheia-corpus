module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Statement
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ZeroSets.Statement
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.Statements

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

def ThetaFunctionTransformation : Prop :=
  ∀ g M : ℕ, 2 ∣ M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (π : Characteristic g M ≃ Characteristic g M) (ζ : Characteristic g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (Characteristic g M), IsQuarterTransversal M T → IsQuarterTransversal M (T.map π.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        ∃ (s : ℂ) (A N : Matrix (Fin g) (Fin g) ℂ), s ≠ 0 ∧ IsUnit A.det ∧
          ∀ (z : Fin g → ℂ) (c : Characteristic g M),
            thetaFunction M (symplecticAction γ τ) (A *ᵥ z) (π c) =
              s * ζ c * exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * thetaFunction M τ z c

def ThetaFunctionTransformationOf : Prop :=
  SymplecticActionSiegel → LevelThetaMem → LevelThetaSpan → ThetaFunctionNonzero →
    ThetaFunctionTransformation

def ThetaConstantSmooth : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : SiegelIndex g → ℂ, ‖t‖ < ε → Siegel (siegelChart τ t)) ∧
    ∀ c : Characteristic g M,
      ContDiffOn ℂ 1 (fun t => thetaConstant M (siegelChart τ t) c) (Metric.ball 0 ε)

def FrameJacobianNonvanishingReduced : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsReducedPoint c τ →
      ∃ f : Frame g M, frameJacobian M τ f ≠ 0

def FrameJacobianTransport : Prop :=
  ∀ g M : ℕ, 2 ∣ M → ∀ γ ∈ symplecticGroup (Fin g) ℤ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    (∃ f : Frame g M, frameJacobian M τ f ≠ 0) →
      ∃ f : Frame g M, frameJacobian M (symplecticAction γ τ) f ≠ 0

def FrameJacobianTransportOf : Prop :=
  SymplecticActionSiegel → ThetaFunctionTransformation → ThetaConstantSmooth →
    FrameJacobianTransport

def FrameJacobianNonvanishingOf : Prop :=
  SymplecticActionSiegel → SiegelReduction → FrameJacobianNonvanishingReduced →
    FrameJacobianTransport → FrameJacobianNonvanishing

def ChiDecayReduced : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsReducedPoint c τ →
      (∃ c' : Characteristic g M, δ ≤ ‖thetaConstant M τ c'‖) ∧
      (∀ c' : Characteristic g M, ‖thetaConstant M τ c'‖ ≤ C) ∧
      ∀ T : Finset (Characteristic g M), IsQuarterTransversal M T →
        ‖eval (thetaVector M τ) (chiProduct T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def ThetaConeClosedOff : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (thetaCone g M),
      (∃ T : Finset (Characteristic g M), IsQuarterTransversal M T ∧ eval x (chiProduct T) ≠ 0) →
        x ∈ thetaCone g M

def ThetaConeClosedOffOf : Prop :=
  SymplecticActionSiegel → SiegelReduction → ThetaFunctionTransformation → ThetaConstantSmooth →
    ChiDecayReduced → ThetaConeClosedOff

def ThetaConeIdealPrime : Prop :=
  ∀ g M : ℕ, (thetaConeIdeal g M).IsPrime

def ThetaConeIdealPrimeOf : Prop :=
  ThetaConstantSmooth → ThetaConeIdealPrime

def ThetaConeTrdegBound : Prop :=
  ∀ (g M : ℕ) (q : Fin (g * (g + 1) / 2 + 2) → MvPolynomial (Characteristic g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + 2)) ℂ, R ≠ 0 ∧ aeval q R ∈ thetaConeIdeal g M

def ThetaConeImageOf : Prop :=
  ThetaConeIdealPrime → ThetaConeTrdegBound → FrameJacobianNonvanishing → ThetaConstantSmooth →
    ThetaConeClosedOff → GraphPresentationExists → ZeroLocusClosureOffDisc → MonicCoverConnected →
      ImmersionOpenIntoGraph → ThetaConeImage

def HalfPeriodsNoCommonZero : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ z : Fin g → ℂ, ∃ c : Characteristic g 2, thetaFunction 2 τ z c ≠ 0

def ThetaChiNonvanishingOf : Prop :=
  HalfPeriodsNoCommonZero → ThetaChiNonvanishing

end AbcNumberFields.ThetaHeights
