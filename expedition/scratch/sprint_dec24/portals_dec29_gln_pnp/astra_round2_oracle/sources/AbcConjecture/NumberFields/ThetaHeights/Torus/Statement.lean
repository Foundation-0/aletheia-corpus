module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Main
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.InjectiveEven
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.StabilizerOrbits

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix MvPolynomial Complex

def ThetaImageCutOutTwo : Prop :=
  ∀ g : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ y : Characteristic g 2 → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (Characteristic g 2) ℂ, G.IsHomogeneous k →
        (∀ z, eval (thetaFunctionVector 2 τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • thetaFunctionVector 2 τ z

def TorsionValuesGiveImageTwo : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ → Siegel τ' →
      (∀ p q, ThetaProportional 2 τ τ' (torsionPoint τ M p q) (torsionPoint τ' M p q)) →
        ∀ z, ∃ z', ThetaProportional 2 τ τ' z z'

def TorsionValuesGiveImageTwoOf : Prop :=
  ThetaTorsionDenseEven → ThetaVectorNonzeroEven → ThetaImageCutOutTwo → TorsionValuesGiveImageTwo

def TorusMapAffineLiftTwo : Prop :=
  ∀ (g : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ), Siegel τ → Siegel τ' →
    (∀ z, ∃ z', ThetaProportional 2 τ τ' z z') →
      ∃ (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), ∀ z, ThetaProportional 2 τ τ' z (R *ᵥ z + b)

def ThetaFactorQuadraticTwo : Prop :=
  ∀ (g : ℕ) (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), Siegel τ → Siegel τ' →
    (∀ z, ThetaProportional 2 τ τ' z (R *ᵥ z + b)) →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
        thetaFunctionVector 2 τ' (R *ᵥ z + b) =
          Complex.exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) • thetaFunctionVector 2 τ z

def ThetaFactorQuadraticTwoOf : Prop :=
  ThetaFunctionDifferentiable → ThetaVectorNonzeroEven → ThetaMapInjectiveTwo →
    ThetaQuasiPeriodic → NowhereZeroExpQuadratic → ThetaFactorQuadraticTwo

def AffineTorusMapSymplecticTwo : Prop :=
  ∀ (g M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ), 0 < M → 2 ∣ M → Siegel τ → Siegel τ' →
    (∀ z, ThetaProportional 2 τ τ' z (R *ᵥ z + b)) →
    (∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ torsionPoint τ M p q + b = torsionPoint τ' M p q + ((2 : ℕ) : ℂ) • latticePoint τ' p' q') →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      CongruentOne (M * 2) γ ∧ τ' = siegelAction γ τ

def AffineTorusMapSymplecticTwoOf : Prop :=
  ThetaQuasiPeriodic → ThetaVectorNonzeroEven → ThetaFactorQuadraticTwo →
    AffineTorusMapSymplecticTwo

def NullClassNonzeroTwo : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Characteristic g M), 0 < M → 2 ∣ M →
    Siegel τ → ∃ c', SameClass M 2 c c' ∧ thetaConstant M τ c' ≠ 0

def NullClassNonzeroTwoOf : Prop :=
  ThetaVectorNonzeroEven → NullClassNonzeroTwo

def NullMapCongruentTwo : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ → Siegel τ' → NullProportional M τ τ' →
      ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
        CongruentOne (M * 2) γ ∧ τ' = siegelAction γ τ

def NullMapCongruentTwoOf : Prop :=
  ThetaNullsGiveTorsionValues → TorsionValuesGiveImageTwo → TorusMapAffineLiftTwo →
    ThetaMapInjectiveTwo → AffineTorusMapSymplecticTwo → NullMapCongruentTwo

def ProportionalThetaNullsSameImageOfTwo : Prop :=
  NullMapCongruentTwo → ThetaFunctionCongruenceTransformation → NullClassNonzeroTwo →
    ProportionalThetaNullsSameImage

def WronskianSingleValuedOfTwo : Prop :=
  NullMapCongruentTwo → ThetaFunctionCongruenceTransformation → NullClassNonzeroTwo →
    ThetaVectorNonzeroEven → ThetaMapInjectiveEven → ThetaSquareMultiplierTrivial →
      WronskianSingleValued

def BiconeLimitEquivalentOfTwo : Prop :=
  NullMapCongruentTwo → ThetaMapInjectiveEven → ThetaCongruenceTransformationExplicit →
    NullClassNonzeroTwo → BiconeLimitEquivalent

def ThetaCommonFactorLinearOfEven : Prop :=
  ThetaMapInjectiveEven → ThetaVectorNonzeroEven → ThetaCommonFactorLinear

def ConjugateFibrePointOfEven : Prop :=
  ThetaBiconeImage → ThetaChiNonvanishing → TwistTransversal → ThetaVectorNonzeroEven →
    ProportionalThetaNullsSameImage → TwistScalarFacts →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ConjugateBiconeZero g M hM → ConjugateFibrePoint g M hM

def FibreJacobianIntegralLevels : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → FibreJacobianIntegral g M

end AbcNumberFields.ThetaHeights
