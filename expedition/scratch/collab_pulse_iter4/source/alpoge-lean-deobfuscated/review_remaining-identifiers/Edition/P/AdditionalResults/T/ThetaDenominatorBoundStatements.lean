/- Reading edition
Defines two propositions, one asserting existence of a level M with logarithmic and
polynomial bounds, the other asserting a polynomially bounded integer δ making δ times the
pairing integral on dual vectors.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.AdditionalResults.T.ThetaTranscendenceProofStatements
set_option autoImplicit false
noncomputable section
namespace ThetaMatrixArithmetic
open Matrix Complex

def AuxiliaryLevelParameterExists : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧
  ∀ (d : ℕ) (η s : ℝ), 0 ≤ η → 0 < s → ∃ M : ℕ, 0 < M ∧
  2 * 2 ^ n * d * (Real.log (2 * M ^ n + 1) + η) + Real.log 3 < M ^ 2 / (90 * s) ∧
  (2 * M ^ n : ℝ) ≤ (d + η + s + 2) ^ c
def EffectivePairingDenominatorBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 2 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η : ℝ)
  (L : AddSubgroup (ι → ℤ)) (N' : ℕ) (ω : ι → ℤ) (W : Submodule ℝ (ι → ℝ)), thetaChar E J θ → IntegralBoundedRelation k θ η →
  0 < N' → (∀ a : ι → ℤ, N' • a ∈ L) → (∀ a ∈ L, ∃ b : ι → ℤ, a = 2 • b) → ω ∈ L → ω ≠ 0 →
  absoluteGaloisGroup E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L) → IsLeast (rationalInvariantSubspaces J (augmentedCoords ω)) W →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + normSq2 E J (augmentedCoords ω) + 2) ^ c ∧
    ∀ w ∈ W, ∀ w' ∈ W, Dual E L w → Dual E L w' → ∃ z : ℤ, δ * logDeriv2 E w w' = z

end ThetaMatrixArithmetic
