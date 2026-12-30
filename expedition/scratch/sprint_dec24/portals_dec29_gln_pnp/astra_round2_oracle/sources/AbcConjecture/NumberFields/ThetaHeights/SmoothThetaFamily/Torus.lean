module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix MvPolynomial Complex

variable {g : ℕ}

def thetaFunctionVector (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : Characteristic g N → ℂ :=
  fun c => thetaFunction N τ z c

def latticePoint (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (τ *ᵥ fun j => (p j : ℂ)) + fun j => (q j : ℂ)

def torsionPoint (τ : Matrix (Fin g) (Fin g) ℂ) (K : ℕ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (K : ℂ)⁻¹ • latticePoint τ p q

def ThetaProportional (N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ thetaFunctionVector N τ' z' = κ • thetaFunctionVector N τ z

def SameClass (M N : ℕ) (c c' : Characteristic g M) : Prop :=
  ∀ j, ((M / N : ℕ) : ℤ) ∣ ((c.1 j : ℕ) : ℤ) - (c'.1 j : ℕ) ∧
    ((M / N : ℕ) : ℤ) ∣ ((c.2 j : ℕ) : ℤ) - (c'.2 j : ℕ)

def ThetaQuasiPeriodic : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : Characteristic g N), τ.IsSymm →
    thetaFunction N τ (z + latticePoint τ p q) c =
      exp (-(Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ))) -
          2 * Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) +
          2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (q j : ℂ))) *
        thetaFunction N τ z c

def ThetaNullsGiveTorsionValues : Prop :=
  ∀ (g N M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ), 0 < M → N ∣ M →
    τ.IsSymm → τ'.IsSymm → NullProportional M τ τ' →
      ThetaProportional N τ τ' (torsionPoint τ M p q) (torsionPoint τ' M p q)

def ThetaVectorNonzero : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 2 ≤ N → Siegel τ →
    thetaFunctionVector N τ z ≠ 0

def ThetaMapInjective : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ), 2 ≤ N → Siegel τ →
    ThetaProportional N τ τ z z' → ∃ p q : Fin g → ℤ, z' = z + (N : ℂ) • latticePoint τ p q

def ThetaMapImmersion : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 2 ≤ N → Siegel τ →
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (thetaFunctionVector N τ z) fun j c =>
        fderiv ℂ (fun w => thetaFunction N τ w c) z (Pi.single j 1)

def ThetaVectorNonzeroEven : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 0 < N → 2 ∣ N → Siegel τ →
    thetaFunctionVector N τ z ≠ 0

def ThetaMapImmersionEven : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 0 < N → 2 ∣ N → Siegel τ →
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (thetaFunctionVector N τ z) fun j c =>
        fderiv ℂ (fun w => thetaFunction N τ w c) z (Pi.single j 1)

def ThetaTorsionDenseEven : Prop :=
  ∀ g N k : ℕ, 0 < N → 2 ∣ N → 0 < k → ∃ m : ℕ, 0 < m ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (Characteristic g N) ℂ), Siegel τ →
      G.IsHomogeneous k → (∀ p q, eval (thetaFunctionVector N τ (torsionPoint τ m p q)) G = 0) →
        ∀ z, eval (thetaFunctionVector N τ z) G = 0

def ThetaTorsionDense : Prop :=
  ∀ g N k : ℕ, 2 ≤ N → 0 < k → ∃ m : ℕ, 0 < m ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (Characteristic g N) ℂ), Siegel τ →
      G.IsHomogeneous k → (∀ p q, eval (thetaFunctionVector N τ (torsionPoint τ m p q)) G = 0) →
        ∀ z, eval (thetaFunctionVector N τ z) G = 0

def ThetaImageCutOut : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ y : Characteristic g N → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (Characteristic g N) ℂ, G.IsHomogeneous k →
        (∀ z, eval (thetaFunctionVector N τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • thetaFunctionVector N τ z

def TorsionValuesGiveImage : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ → Siegel τ' →
      (∀ p q, ThetaProportional N τ τ' (torsionPoint τ M p q) (torsionPoint τ' M p q)) →
        ∀ z, ∃ z', ThetaProportional N τ τ' z z'

def TorsionValuesGiveImageOf : Prop :=
  ThetaTorsionDense → ThetaVectorNonzero → ThetaImageCutOut → TorsionValuesGiveImage

def TorusMapLift : Prop :=
  ∀ (g N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ), 2 ≤ N → Siegel τ → Siegel τ' →
    (∀ z, ∃ z', ThetaProportional N τ τ' z z') →
      ∃ F : (Fin g → ℂ) → Fin g → ℂ, Differentiable ℂ F ∧ ∀ z, ThetaProportional N τ τ' z (F z)

def TorusMapLiftOf : Prop :=
  ThetaMapInjective → ThetaMapImmersion → ThetaVectorNonzero → TorusMapLift

def LiftPeriodic : Prop :=
  ∀ (g N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℂ) → Fin g → ℂ), 2 ≤ N →
    Siegel τ → Siegel τ' → Continuous F → (∀ z, ThetaProportional N τ τ' z (F z)) →
      ∀ p q : Fin g → ℤ, ∃ μ : Fin g → ℂ, ∀ z,
        F (z + (N : ℂ) • latticePoint τ p q) = F z + μ

def LiftPeriodicOf : Prop :=
  ThetaQuasiPeriodic → ThetaMapInjective → LiftPeriodic

def TorusMapAffine : Prop :=
  ∀ (g K : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (F : (Fin g → ℂ) → Fin g → ℂ), 0 < K → Siegel τ →
    Differentiable ℂ F →
    (∀ p q : Fin g → ℤ, ∃ μ : Fin g → ℂ, ∀ z, F (z + (K : ℂ) • latticePoint τ p q) = F z + μ) →
      ∃ (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), ∀ z, F z = R *ᵥ z + b

def AffineTorusMapSymplectic : Prop :=
  ∀ (g N M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ), 2 ≤ N → 0 < M → N ∣ M → Siegel τ → Siegel τ' →
    (∀ z, ThetaProportional N τ τ' z (R *ᵥ z + b)) →
    (∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ torsionPoint τ M p q + b = torsionPoint τ' M p q + (N : ℂ) • latticePoint τ' p' q') →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      CongruentOne (M * N) γ ∧ τ' = siegelAction γ τ

def NullCongruenceTransformation : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      CongruentOne (M * N) γ → ∃ ε : Characteristic g M → ℂ, (∀ c, ε c ≠ 0) ∧
        (∀ c c', SameClass M N c c' → ε c = ε c') ∧
        ∀ τ, Siegel τ → ∃ κ : ℂ, κ ≠ 0 ∧
          ∀ c, thetaConstant M (siegelAction γ τ) c = κ * ε c * thetaConstant M τ c

def NullClassNonzero : Prop :=
  ∀ (g N M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Characteristic g M), 2 ≤ N → 0 < M →
    N ∣ M → Siegel τ → ∃ c', SameClass M N c c' ∧ thetaConstant M τ c' ≠ 0

def NullClassNonzeroOf : Prop :=
  ThetaVectorNonzero → NullClassNonzero

end AbcNumberFields.ThetaHeights
