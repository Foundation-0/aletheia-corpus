/- Reading edition
States that a connected family with bounded imaginary period parts yields a rational Lie
algebra containing period differences whose brackets are spanned by monodromy conjugation
differences.
-/

import P.MixedShimura.M.MonodromyAndPlaceCountingInputs
import P.MixedShimura.E.EquivariantPeriodMapsAndCycles
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.uniformHeightOrSubspace
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def AlgebraicMonodromyLieStatement : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair (g + r) d e))
  (Γ : Subgroup (SubFamily (g + r))) (C : ℝ), IsEquivariantSheetCover h S Γ → IsConnected S → (∀ p ∈ S, sym p.2.1 ∈ siegelBlockMatrices g r) →
  (∀ γ ∈ Γ, FixesLowVectors γ) → (∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → Real.exp (-R) ≤ ‖eval p.1 h‖ →
    ∀ i i', |(hSignSq (sym p.2.1 : CoordinateFamily (g + r)) i i').im| ≤ C * R) →
  ∃ 𝔩 : Lie (g + r), (∀ p ∈ S, ∀ q ∈ S, inducedMap (sym p.2.1 : CoordinateFamily (g + r)) - inducedMap (sym q.2.1 : CoordinateFamily (g + r)) ∈ MixedShimura2.degreeBlock 𝔩) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → SubFamily (g + r)), (∀ i, γ i ∈ Γ) ∧ ∀ Y, IsParabolicInfinitesimal Y →
      A * Y - Y * A = ∑ i, c i • (intToRat (γ i).1 * Y * intToRat (γ i)⁻¹.1 - Y)
end MixedShimura2.Special2
