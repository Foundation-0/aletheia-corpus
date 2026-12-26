/- Reading edition
Defines several effective propositions bounding Lie algebra sizes, kernel test levels,
conjugated commutant entries, finite orbit representatives, and field degrees with
exponents controlled by an explicit tower function.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.D.DyadicThetaDependenceHypotheses
set_option autoImplicit false
noncomputable section
namespace Siegel2.ThetaAndLieBounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def LieSizeExponentBound : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ GrowthBounds.E 13 R₀ ∧
  ∀ (𝔩 : Lie g) τ, TorsionMatrixCompatibility 𝔩 τ →
  (∀ N, IsReduced3 c τ → PrimePowerOrbitLocalSpec (intStep 𝔩) N → ThetaMatrixArithmetic.Small2 (intStep 𝔩) ((N + 2) ^ κ)) ∧
  ∀ X : ℝ, 0 ≤ X → ThetaMatrixArithmetic.Small2 (intStep 𝔩) X → ∃ N : ℕ, PrimePowerOrbitLocalSpec (intStep 𝔩) N ∧ (N : ℝ) ≤ (X + 2) ^ κ
def KernelTestSizeBound : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ GrowthBounds.E 14 R₀ ∧
  ∀ (𝔩 : Lie g) τ (N : ℕ) (X : ℝ), IsReduced3 c τ → IsOptimalLieSubalgebra 𝔩 τ →
  PrimePowerOrbitLocalSpec (intStep 𝔩) N → N ≤ X → ThetaMatrixArithmetic.Small2 (ThetaMatrixArithmetic.IntLatticeEnd (-hcLe2 τ)) X → ∃ N', KernelTestBounds τ N' ∧ (N' : ℝ) ≤ (X + 2) ^ κ
def CommutantConjEntryBound : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ GrowthBounds.E 12 R₀ ∧
  ∀ (𝔫 𝔷 : Lie g) τ τ' (γ : SubFamily g) D v, IsReduced3 c τ → TorsionMatrixCompatibility 𝔫 τ →
  TorsionMatrixCompatibility 𝔷 τ → (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) → τ' ∈ lieLocus 𝔫 τ → IsReduced3 c (act2 γ.1 τ') → IsCellProjection 𝔷 D v →
  ∀ a b i j, |((γ.1 * map_mem2 v (single a b 1) * γ⁻¹.1) i j : ℝ)| ≤ C * D ^ 2
def FiniteOrbitRepresentatives : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ GrowthBounds.E 15 R₀ ∧
  ∀ (τ : CoordinateFamily g) (X Y : ℕ), IsReduced3 c τ → ∃ S : Finset (CoordinateFamily g),
  S.card ≤ (X + Y + 2) ^ κ ∧ ∀ 𝔫 t τ' (γ : SubFamily g), IsMinimalLie 𝔫 τ → PrimePowerOrbitLocalSpec (intStep 𝔫) X → τ' ∈ lieLocus 𝔫 τ → RationalSlTwoFrame 𝔫 t τ' →
    |(t * t).trace| ≤ Y → IsReduced3 c (act2 γ.1 τ') → act2 γ.1 τ' ∈ S
def FieldDegreeOrbitBound : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < M → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → M ≤ R₀ → M ^ (2 * g) ≤ R₀ → ∃ C : ℕ, C ≤ GrowthBounds.E 1 R₀ ∧
  ∀ (τ : CoordinateFamily g) (k : ComplexSubfield) (S : Finset (CoordinateFamily g)),
  FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
  (∀ σ, Invariant2 k σ → ∃ (τ' : CoordinateFamily g) (u : _) (γ : SubFamily g), GaloisCompatibleData σ τ τ' u ∧ act2 γ.1 τ' ∈ S) →
  ∃ k₁, Support2 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card)
def KernelTestTransferBound : Prop := ∀ g, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → ∃ κ : ℕ, κ ≤ GrowthBounds.E 16 R₀ ∧
  ∀ (𝔫 : Lie g) τ τ₁ X N₁, TorsionMatrixCompatibility 𝔫 τ → 𝔫 ≤ partner τ → τ₁ ∈ lieLocus 𝔫 τ → PrimePowerOrbitLocalSpec (intStep 𝔫) X →
  KernelTestBounds τ₁ N₁ → ∃ N, KernelTestBounds τ N ∧ N ≤ (X + N₁ + 2) ^ κ

end Siegel2.ThetaAndLieBounds
