/- Reading edition
States an effective proposition: for a connected cover of a polynomial slice with bounded
size data, explicit orbit and Lie data exist with congruence-sparsity alternatives,
controlled by an exponent below an explicit tower bound.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.S.SiegelChainAndBlockDefinitions
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def EffectiveDomainAndChartBounds : Prop := ∀ (g c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 12 R₀ ∧
  ∀ (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (ParameterFiberPair (g + g) (Option d) e)) (Γ : Subgroup (SubFamily (g + g)))
  (ρ : Bool → Γ →* SubFamily g), 2 ≤ X → IsHeightBounded3 X h → MvPolynomial.X none ∣ h → IsEquivariantSheetCover (complexify2 h) S Γ → IsBasedInDomain S → IsConnected S →
  IsBlockDiagonalFamily S Γ ρ → (∀ γ ∈ Γ, CongruentMod 4 γ.1 1) → IsFiniteUpToGroup X S Γ → HasSubalgebraBound c₀ X S →
  ∃ r y n β remaining_condition T, ParabolicData (complexify2 h) S Γ ρ X r y n β remaining_condition T ∧
    ∀ s ∈ S, ∀ (𝔥 : Lie g) (N : ℕ) (v : TensorMatrix g ℤ) (K : ℕ) (κ : Fin n → SubFamily g),
      IsSubalgebraAdmissible 𝔥 (sym (blockComponent3 false s.2.1)) → IsCellProjection 𝔥 N v → (N : ℝ) ≤ Real.exp X →
      Small2 (sym (blockComponent3 false s.2.1)) (X ^ c) ∨ ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → ∀ i,
          ((∃ b, HasTaggedMatrixLimit (fun u => blockComponent3 false (β i u).1) b ∧ HasTaggedMatrixLimit (fun u => blockComponent3 true (β i u).1) (act5 (κ i) b)) →
            blockComponent3 true s.2.1 ≠ act5 (κ i) (blockComponent3 false s.2.1) → ∀ v' : TensorMatrix g ℤ, IsSpanQuotient K c fun γ : Γ =>
              placeDividesInt l (adjointKron (ρ true γ * κ i * (ρ false γ)⁻¹) * v - v' * adjointKron (ρ true γ * κ i * (ρ false γ)⁻¹))) ∧
          (ρ false (T i) ≠ 1 → IsSpanQuotient K c fun γ : Γ =>
            placeDividesInt l (adTensor ((ρ false (γ * T i * γ⁻¹)).1 - 1) * v - v * adTensor ((ρ false (γ * T i * γ⁻¹)).1 - 1)))

end Siegel2.uniformHeightOrSubspace
