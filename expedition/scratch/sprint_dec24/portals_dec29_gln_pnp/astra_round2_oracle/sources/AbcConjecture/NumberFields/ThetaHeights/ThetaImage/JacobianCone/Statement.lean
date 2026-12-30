module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ThetaCone.Statement
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.Statement
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.SiegelBound

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

def jacobianCone (g M : ℕ) : Set (Characteristic g M ⊕ Frame g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧ ∃ s : ℂ,
    x = Sum.elim (fun c => s * thetaConstant M τ c) (fun f => s ^ frameDegree g * frameJacobian M τ f)}

def jacobianConeIdeal (g M : ℕ) : Ideal (MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ) :=
  vanishingIdeal ℂ (jacobianCone g M)

def FrameJacobianSmooth : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : SiegelIndex g → ℂ, ‖t‖ < ε → Siegel (siegelChart τ t)) ∧
    ∀ f : Frame g M,
      ContDiffOn ℂ 1 (fun t => frameJacobian M (siegelChart τ t) f) (Metric.ball 0 ε)

def JacobianConeIdealPrime : Prop :=
  ∀ g M : ℕ, (jacobianConeIdeal g M).IsPrime

def JacobianConeIdealPrimeOf : Prop :=
  ThetaConstantSmooth → FrameJacobianSmooth → JacobianConeIdealPrime

def JacobianConeTrdegBound : Prop :=
  ∀ (g M : ℕ) (q : Fin (g * (g + 1) / 2 + 2) → MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + 2)) ℂ, R ≠ 0 ∧ aeval q R ∈ jacobianConeIdeal g M

def JacobianConeTrdegBoundOf : Prop :=
  SiegelDimensionBound → JacobianConeTrdegBound

def JacobianConeClosedOff : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (jacobianCone g M),
      (∃ T : Finset (Characteristic g M), IsQuarterTransversal M T ∧
        eval (fun c => x (Sum.inl c)) (chiProduct T) ≠ 0) → x ∈ jacobianCone g M

def JacobianConeClosedOffOf : Prop :=
  SymplecticActionSiegel → SiegelReduction → JacobianModularRoots → ThetaConstantSmooth →
    FrameJacobianSmooth → ChiDecayReduced → JacobianConeClosedOff

def JacobianConeImage : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (jacobianConeIdeal g M),
      (∃ T : Finset (Characteristic g M), IsQuarterTransversal M T ∧
        eval (fun c => x (Sum.inl c)) (chiProduct T) ≠ 0) → x ∈ jacobianCone g M

def JacobianConeImageOf : Prop :=
  JacobianConeIdealPrime → JacobianConeTrdegBound → FrameJacobianNonvanishing →
    ThetaConstantSmooth → FrameJacobianSmooth → JacobianConeClosedOff → GraphPresentationExists →
      ZeroLocusClosureOffDisc → MonicCoverConnected → ImmersionOpenIntoGraph → JacobianConeImage

def ThetaJacobianImageOf : Prop :=
  JacobianConeImage → ThetaChiNonvanishing → ThetaJacobianImage

end AbcNumberFields.ThetaHeights
