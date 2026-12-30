module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ThetaCone.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

def zJacobian (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → Characteristic g M) : ℂ :=
  (Matrix.of fun s t : Option (Fin g) =>
    t.elim (thetaFunction M τ z (I s)) fun j =>
      fderiv ℂ (fun w => thetaFunction M τ w (I s)) z (Pi.single j 1)).det

def thetaBicone (g M : ℕ) : Set (Characteristic g M ⊕ Characteristic g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧ ∃ (z : Fin g → ℂ) (s r : ℂ),
    x = Sum.elim (s • thetaVector M τ) (r • fun c => thetaFunction M τ z c)}

def thetaBiconeIdeal (g M : ℕ) : Ideal (MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) :=
  vanishingIdeal ℂ (thetaBicone g M)

def ThetaBiconeImage : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (thetaBiconeIdeal g M),
      (∃ T : Finset (Characteristic g M), IsQuarterTransversal M T ∧
        eval (fun c => x (Sum.inl c)) (chiProduct T) ≠ 0) →
      (∃ c : Characteristic g M, x (Sum.inr c) ≠ 0) → x ∈ thetaBicone g M

def ThetaFunctionSmooth : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : SiegelIndex g → ℂ, ‖t‖ < ε → Siegel (siegelChart τ t)) ∧
    ∀ c : Characteristic g M,
      ContDiffOn ℂ 1 (fun p : (SiegelIndex g → ℂ) × (Fin g → ℂ) =>
        thetaFunction M (siegelChart τ p.1) p.2 c) (Metric.ball 0 ε ×ˢ Set.univ)

def ZJacobianNonvanishingReduced : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsReducedPoint c τ →
      ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → Characteristic g M, zJacobian M τ z I ≠ 0

def ZJacobianNonvanishing : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → Characteristic g M, zJacobian M τ z I ≠ 0

def ZJacobianNonvanishingOf : Prop :=
  SymplecticActionSiegel → SiegelReduction → ThetaFunctionTransformation → ThetaFunctionSmooth →
    ZJacobianNonvanishingReduced → ZJacobianNonvanishing

def ThetaBiconeClosedOff : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (thetaBicone g M),
      (∃ T : Finset (Characteristic g M), IsQuarterTransversal M T ∧
        eval (fun c => x (Sum.inl c)) (chiProduct T) ≠ 0) →
      (∃ c : Characteristic g M, x (Sum.inr c) ≠ 0) → x ∈ thetaBicone g M

def ThetaBiconeClosedOffOf : Prop :=
  SymplecticActionSiegel → SiegelReduction → ThetaFunctionTransformation → ThetaFunctionSmooth →
    ChiDecayReduced → HalfPeriodsNoCommonZero → ThetaBiconeClosedOff

def ThetaBiconeIdealPrime : Prop :=
  ∀ g M : ℕ, (thetaBiconeIdeal g M).IsPrime

def ThetaBiconeIdealPrimeOf : Prop :=
  ThetaFunctionSmooth → ThetaBiconeIdealPrime

def ThetaBiconeTrdegBound : Prop :=
  ∀ (g M : ℕ)
    (q : Fin (g * (g + 1) / 2 + g + 3) → MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + g + 3)) ℂ, R ≠ 0 ∧ aeval q R ∈ thetaBiconeIdeal g M

def ThetaBiconeImageOf : Prop :=
  ThetaBiconeIdealPrime → ThetaBiconeTrdegBound → FrameJacobianNonvanishing →
    ZJacobianNonvanishing → ThetaConstantSmooth → ThetaFunctionSmooth → ThetaBiconeClosedOff →
      GraphPresentationExists → ZeroLocusClosureOffDisc → MonicCoverConnected →
        ImmersionOpenIntoGraph → ThetaBiconeImage

end AbcNumberFields.ThetaHeights
