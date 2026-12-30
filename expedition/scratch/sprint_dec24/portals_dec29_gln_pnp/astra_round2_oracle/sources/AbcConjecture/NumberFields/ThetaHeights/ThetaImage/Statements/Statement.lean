module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

def ThetaProductsSpan : Prop :=
  ∀ g : ℕ, ∃ N₀ : ℕ, ∀ a b : ℕ, N₀ ≤ a → N₀ ≤ b → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ F : (Fin g → ℂ) → ℂ, IsLevelTheta (a + b) τ F → F ∈ productSpan a b τ

def ThetaConeImage : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ zeroLocus ℂ (thetaConeIdeal g M),
      (∃ T : Finset (Characteristic g M), IsQuarterTransversal M T ∧ eval x (chiProduct T) ≠ 0) →
        x ∈ thetaCone g M

def ThetaChiNonvanishing : Prop :=
  ∀ g M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∃ T : Finset (Characteristic g M), IsQuarterTransversal M T ∧ eval (thetaVector M τ) (chiProduct T) ≠ 0

def FrameJacobianNonvanishing : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ f : Frame g M, frameJacobian M τ f ≠ 0

def SymplecticActionSiegel : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      IsUnit (symplecticDenominator γ τ).det ∧ Siegel (symplecticAction γ τ) ∧
        ∀ γ' ∈ symplecticGroup (Fin g) ℤ,
          symplecticAction (γ' * γ) τ = symplecticAction γ' (symplecticAction γ τ)

def MinkowskiReduction : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      let Y' := (U.map (Int.cast : ℤ → ℝ))ᵀ * Y * U.map (Int.cast : ℤ → ℝ)
      (∀ i j, i ≤ j → Y' i i ≤ Y' j j) ∧ (∀ i j, i < j → 2 * |Y' i j| ≤ Y' i i) ∧
        ∀ m : Fin g → ℝ, c * ∑ i, Y' i i * m i ^ 2 ≤ m ⬝ᵥ Y' *ᵥ m

def ImagDetMaximum : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, ∀ γ' ∈ symplecticGroup (Fin g) ℤ,
      ((symplecticAction γ' τ).map Complex.im).det ≤ ((symplecticAction γ τ).map Complex.im).det

def SiegelReduction : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, IsReducedPoint c (symplecticAction γ τ)

def SiegelReductionOf : Prop :=
  SymplecticActionSiegel → MinkowskiReduction → ImagDetMaximum → SiegelReduction

def LevelThetaMem : Prop :=
  ∀ (g a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → Siegel τ →
    ∀ u : Fin g → ℤ, IsLevelTheta a τ (levelTheta a τ u)

def LevelThetaSpan : Prop :=
  ∀ (g a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → Siegel τ →
    ∀ f : (Fin g → ℂ) → ℂ, IsLevelTheta a τ f → f ∈ Submodule.span ℂ (Set.range (levelTheta a τ))

def LevelThetaProduct : Prop :=
  ∀ (g a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < a → 0 < b → Siegel τ →
    ∀ (u v : Fin g → ℤ) (z : Fin g → ℂ),
      levelTheta a τ u z * levelTheta b τ v z =
        ∑' d : Fin g → ℤ, productCoeff a b τ u v d * levelTheta (a + b) τ (u + v + (a : ℤ) • d) z

def ProductCoeffDominance : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ K : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    IsReducedPoint c τ → ∀ κ : ℝ, K ≤ κ → ∀ ρ : Fin g → ℝ, (∀ j, |ρ j| ≤ 1 / (2 * κ)) →
      Summable (fun d : Fin g → ℤ => Real.exp (-(Real.pi * κ *
        ((fun j => (d j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d j : ℝ) + ρ j)))) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, Real.exp (-(Real.pi * κ *
        ((fun j => (d.1 j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d.1 j : ℝ) + ρ j))) <
        Real.exp (-(Real.pi * κ * (ρ ⬝ᵥ τ.map Complex.im *ᵥ ρ)))

def ProductsSpanReduced : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ N₀ : ℕ, ∀ a b : ℕ, N₀ ≤ a → N₀ ≤ b →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsReducedPoint c τ →
      ∀ F : (Fin g → ℂ) → ℂ, IsLevelTheta (a + b) τ F → F ∈ productSpan a b τ

def ProductsSpanReducedOf : Prop :=
  LevelThetaMem → LevelThetaSpan → LevelThetaProduct → ProductCoeffDominance → ProductsSpanReduced

def LevelThetaTransport : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ), IsUnit A.det ∧
        ∀ a : ℕ, 0 < a → ∀ f : (Fin g → ℂ) → ℂ,
          IsLevelTheta a (symplecticAction γ τ) f ↔
            IsLevelTheta a τ (fun z => exp (a * q z) * f (A *ᵥ z + ε))

def ThetaProductsSpanOf : Prop :=
  SymplecticActionSiegel → SiegelReduction → ProductsSpanReduced → LevelThetaTransport →
    ThetaProductsSpan

end AbcNumberFields.ThetaHeights
