module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.ThetaSeries
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.ReducedForms.LatticeSumDominance
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

def thetaChar (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, exp (Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ τ *ᵥ
      fun j => (n j : ℂ) + α j) +
    2 * Real.pi * I * ((fun j => (n j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)))

def thetaFrameValue (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Characteristic g M ⊕ Frame g M → ℂ :=
  Sum.elim (thetaConstant M τ) (frameJacobian M τ)

def thetaFrameWeight (g M : ℕ) : Characteristic g M ⊕ Frame g M → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => frameDegree g)

def GaussianFourierMatrix : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∃ h : ℂ, h ^ 2 = (-(I • τ)).det ∧
    ∀ ξ : Fin g → ℝ,
      ∫ x : Fin g → ℝ, exp (Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ)) -
          2 * Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ fun j => (ξ j : ℂ))) =
        h⁻¹ * exp (-(Real.pi * I * ((fun j => (ξ j : ℂ)) ⬝ᵥ τ⁻¹ *ᵥ fun j => (ξ j : ℂ))))

def LatticePoissonTheta : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∀ α β : Fin g → ℝ,
    thetaChar τ α β = ∑' m : Fin g → ℤ, ∫ x : Fin g → ℝ,
      exp (Real.pi * I * ((fun j => (x j : ℂ) + α j) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ) + α j) +
        2 * Real.pi * I * ((fun j => (x j : ℂ) + α j) ⬝ᵥ fun j => (β j : ℂ)) -
        2 * Real.pi * I * ((fun j => (m j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)))

def ThetaCharInversion : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∃ h : ℂ, h ^ 2 = (-(I • τ)).det ∧
    ∀ α β : Fin g → ℝ, thetaChar (-τ⁻¹) α β =
      h * exp (2 * Real.pi * I * (α ⬝ᵥ β : ℝ)) * thetaChar τ β (-α)

def ThetaCharTranslation : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∀ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm →
    ∀ α β : Fin g → ℝ, thetaChar (τ + B.map (Int.cast : ℤ → ℂ)) α β =
      exp (-(Real.pi * I * ((α ⬝ᵥ B.map (Int.cast : ℤ → ℝ) *ᵥ α : ℝ) +
          (α ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))) *
        thetaChar τ α (β + B.map (Int.cast : ℤ → ℝ) *ᵥ α + fun j => (B j j : ℝ) / 2)

def ThetaCharUnimodular : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∀ U : Matrix (Fin g) (Fin g) ℤ,
    IsUnit U.det → ∀ α β : Fin g → ℝ,
      thetaChar (U.map (Int.cast : ℤ → ℂ) * τ * (U.map (Int.cast : ℤ → ℂ))ᵀ) α β =
        thetaChar τ ((U.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ α) ((U.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ β)

def ThetaCharSymmetries : Prop :=
  ∀ g : ℕ, (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ) (k : Fin g → ℤ),
      thetaChar τ (α + fun j => (k j : ℝ)) β = thetaChar τ α β ∧
        thetaChar τ α (β + fun j => (k j : ℝ)) =
          exp (2 * Real.pi * I * (α ⬝ᵥ fun j => (k j : ℝ) : ℝ)) * thetaChar τ α β) ∧
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (α β : Fin g → ℝ), thetaChar τ (-α) (-β) = thetaChar τ α β) ∧
    ∀ (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Characteristic g M),
      thetaConstant M τ c =
        thetaChar τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ((c.2 j : ℕ) : ℝ) / M)

def SymplecticGenerators : Prop :=
  ∀ g : ℕ, Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ} = ⊤

def ThetaConstantModular : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : Characteristic g M ≃ Characteristic g M) (ζ : Characteristic g M → ℂ),
      (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        ∃ h : ℂ, h ^ 2 = (symplecticDenominator γ τ).det ∧
          ∀ c, thetaConstant M (symplecticAction γ τ) c = h * ζ c * thetaConstant M τ (σ c)

def JacobianModular : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : Characteristic g M ≃ Characteristic g M) (ζ : Characteristic g M → ℂ),
      (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        ∃ h : ℂ, h ^ 2 = (symplecticDenominator γ τ).det ∧
          (∀ c, thetaConstant M (symplecticAction γ τ) c = h * ζ c * thetaConstant M τ (σ c)) ∧
          ∀ f : Frame g M, frameJacobian M (symplecticAction γ τ) f =
            h ^ frameDegree g * (∏ s, ζ (f s)) * frameJacobian M τ (fun s => σ (f s))

def ThetaCongruence : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ C : Matrix (Fin g) (Fin g) ℤ, C.IsSymm →
    (∀ i j, (L : ℤ) ∣ C i j) → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      IsUnit (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
        Siegel (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) ∧
        ∃ κ : ℂ, κ ^ 2 = (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧ ∀ c : Characteristic g M,
          thetaConstant M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) c = κ * thetaConstant M τ c

def JacobianCongruence : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ C : Matrix (Fin g) (Fin g) ℤ, C.IsSymm →
    (∀ i j, (L : ℤ) ∣ C i j) → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      IsUnit (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
        Siegel (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) ∧
        ∃ κ : ℂ, κ ^ 2 = (C.map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
          (∀ c : Characteristic g M,
            thetaConstant M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) c =
              κ * thetaConstant M τ c) ∧
          ∀ f : Frame g M, frameJacobian M (τ * (C.map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) f =
            κ ^ frameDegree g * frameJacobian M τ f

def WeightSplitting : Prop :=
  ∀ g M : ℕ, 1 ≤ g → 2 ∣ M → 0 < M → ∀ G : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ,
    (∀ τ, Siegel τ → aeval (thetaFrameValue M τ) G = 0) →
      ∀ m τ, Siegel τ →
        aeval (thetaFrameValue M τ) (weightedHomogeneousComponent (thetaFrameWeight g M) m G) = 0

def ThetaNoCommonZero : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∃ c : Characteristic g M, thetaConstant M τ c ≠ 0

def JacobianBound : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∃ K : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ f : Frame g M,
      ∃ c : Characteristic g M, ‖frameJacobian M τ f‖ ≤ K * ‖thetaConstant M τ c‖ ^ frameDegree g

def ThetaCharInversionOf : Prop := GaussianFourierMatrix → LatticePoissonTheta → ThetaCharInversion

def ThetaConstantModularOf : Prop :=
  ThetaCharInversion → ThetaCharTranslation → ThetaCharUnimodular → ThetaCharSymmetries →
    SymplecticGenerators → SymplecticActionSiegel → ThetaConstantModular

def JacobianModularOf : Prop :=
  ThetaConstantModular → ThetaMomentRegular → ThetaDerivMoment → SymplecticActionSiegel →
    ThetaNoCommonZero → JacobianModular

def ThetaCongruenceOf : Prop :=
  ThetaCharInversion → ThetaCharTranslation → ThetaCharSymmetries → ThetaCongruence

def JacobianCongruenceOf : Prop :=
  ThetaCongruence → ThetaMomentRegular → ThetaDerivMoment → ThetaNoCommonZero →
    JacobianCongruence

def WeightSplittingOf : Prop := JacobianCongruence → WeightSplitting

def JacobianBoundOf : Prop :=
  JacobianModular → SymplecticActionSiegel → SiegelReduction → SiegelDominance →
    ThetaDerivMoment → JacobianBound

end AbcNumberFields.ThetaHeights
