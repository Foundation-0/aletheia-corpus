/- Reading edition
Defines statements comparing quadratic norms under the Siegel action, choosing good base
points for polynomial slices with separated finite zero sets, and producing reference
points with equivalence bounds for covers.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.S.SiegelPeriodComparisonStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def SiegelQuadraticNormComparisons : Prop := ∀ g, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ GrowthBounds.E 1 R₀ ∧
  1 ≤ C ∧ ∀ τ ∈ siegelProof g, (∀ (γ : SubFamily g) x, quadraticForm3 (act2 γ.1 τ) (repMatrix ℝ γ *ᵥ x) = quadraticForm3 τ x) ∧
  (∀ B, 1 ≤ B → Control B (hcLe2 τ) → Control (C * B ^ 2) τ) ∧ Eqv 1 τ τ ∧ ∀ τ' ∈ siegelProof g,
    (∀ (B μ : ℝ) (A : MatrixFamily g ℝ), 0 ≤ μ → Control B (hcLe2 τ) → Control B (hcLe2 τ') → (∀ x, quadraticForm3 τ' (A *ᵥ x) ≤ μ ^ 2 * quadraticForm3 τ x) →
      Control (C * B * μ) A) ∧ ∀ κ, 1 ≤ κ → Eqv κ τ τ' → Eqv κ τ' τ ∧ (∀ κ', κ ≤ κ' → Eqv κ' τ τ') ∧
      (∀ κ' τ'', 0 ≤ κ' → Eqv κ' τ' τ'' → Eqv (κ * κ') τ τ'') ∧ (∀ γ : SubFamily g, Eqv κ (act2 γ.1 τ) (act2 γ.1 τ')) ∧
      (∀ B, Control B (hcLe2 τ) → Control (κ * B) (hcLe2 τ')) ∧
      ∀ (B : ℝ) (γ : SubFamily g), τ' = act2 γ.1 τ → Control B (hcLe2 τ) → Control (C * B * κ) γ.1 ∧ Control (C * B * κ) (γ⁻¹).1
def GoodSliceBasePointExists : Prop := ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 0 R₀ ∧
  ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → IsHeightBounded3 X h →
  h ≠ 0 → MvPolynomial.X none ∣ h → ∃ (r ε : ℝ) (a : d → ℂ) (o : Option d → ℂ) (D : MvPolynomial (Option d) ℂ),
    let b := upperRay r a I
    0 < r ∧ 0 < ε ∧ (∀ y ∈ ball a ε, ∀ u ∈ upperHalf, eval (upperRay r y u) (complexify2 h) ≠ 0) ∧
    (∀ o', eval o' D ≠ 0 → IsMaximalFiber (complexify2 h) b o') ∧ eval o D ≠ 0 ∧ (hPrimeCase (complexify2 h) b o).Finite ∧
    (hPrimeCase (complexify2 h) b o).Nonempty ∧ ((hPrimeCase (complexify2 h) b o).ncard : ℝ) ≤ X ∧ IsWellSeparated (hPrimeCase (complexify2 h) b o) (Real.exp (-X ^ c)) ∧
    ∀ m Q : ℕ, 0 < Q → m ≤ Q → IsSmallRationalPoint (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)
def CoverReferencePointEquivalences : Prop := ∀ (g c₀ : ℕ), ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 4 R₀ ∧
  ∀ (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (ParameterFiberPair (g + g) (Option d) e)) (Γ : Subgroup (SubFamily (g + g)))
  (ρ : Bool → Γ →* SubFamily g), 2 ≤ X → IsHeightBounded3 X h → MvPolynomial.X none ∣ h → IsEquivariantSheetCover (complexify2 h) S Γ → IsBasedInDomain S → IsConnected S →
  IsBlockDiagonalFamily S Γ ρ → (∀ γ ∈ Γ, CongruentMod 4 γ.1 1) → IsFiniteUpToGroup X S Γ → HasSubalgebraBound c₀ X S →
  ∃ r y n β remaining_condition T A a τ₀, ParabolicData (complexify2 h) S Γ ρ X r y n β remaining_condition T ∧ TaggedIndex c₀ ρ (weightPairs S) A a τ₀ (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : SubFamily g, Control (Real.exp (X ^ c)) (hcLe2 (act2 α.1 (τ₀ false)))) ∧
    ∀ i j, Eqv (Real.exp (X ^ c)) (τ₀ j) (act2 (ρ j (T i)).1 (τ₀ j)) ∧
      ∀ b, HasTaggedMatrixLimit (fun u => blockComponent3 j (β i u).1) b → Eqv (Real.exp (X ^ c)) (τ₀ j) (sym b)

end Siegel2.uniformHeightOrSubspace
