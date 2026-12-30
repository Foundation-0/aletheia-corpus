module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.Torus

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix

def CongruentThetaNullsScalar : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      γ ∈ symplecticGroup (Fin g) ℤ → CongruentOne (M * N) γ → Siegel τ →
        NullProportional M τ (siegelAction γ τ) → InNullStabilizer M γ

def CongruentThetaNullsScalarOf : Prop :=
  NullCongruenceTransformation → NullClassNonzero → CongruentThetaNullsScalar

def SiegelGenericFree : Prop :=
  ∀ g : ℕ, ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      siegelAction γ τ = τ → γ = 1 ∨ γ = -1

def SiegelActionOne : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), siegelAction 1 τ = τ

def ThetaFunctionDifferentiable : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Characteristic g M), Siegel τ →
    Differentiable ℂ fun z => thetaFunction M τ z c

def NowhereZeroExpQuadratic : Prop :=
  ∀ (g K : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (κ : (Fin g → ℂ) → ℂ), 0 < K → Siegel τ →
    Differentiable ℂ κ → (∀ z, κ z ≠ 0) →
    (∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + (K : ℂ) • latticePoint τ p q) = Complex.exp (a ⬝ᵥ z + c) * κ z) →
    ∃ (Q : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ z = Complex.exp (z ⬝ᵥ Q *ᵥ z + a ⬝ᵥ z + c)

def ThetaFactorQuadratic : Prop :=
  ∀ (g N : ℕ) (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), 2 ≤ N → Siegel τ →
    Siegel τ' → (∀ z, ThetaProportional N τ τ' z (R *ᵥ z + b)) →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
        thetaFunctionVector N τ' (R *ᵥ z + b) = Complex.exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) • thetaFunctionVector N τ z

def ThetaFactorQuadraticOf : Prop :=
  ThetaFunctionDifferentiable → ThetaVectorNonzero → ThetaMapInjective → ThetaQuasiPeriodic →
    NowhereZeroExpQuadratic → ThetaFactorQuadratic

def AffineTorusMapSymplecticOf : Prop :=
  ThetaQuasiPeriodic → ThetaVectorNonzero → ThetaFactorQuadratic → AffineTorusMapSymplectic

end AbcNumberFields.ThetaHeights
