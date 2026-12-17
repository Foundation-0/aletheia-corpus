/- Reading edition
Defines effective statements about well-separated finite zero sets of polynomial slices
and paths avoiding them, yielding monodromy words of bounded length that generate the
cover group action.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.M.MonodromyConnectivityStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def DiagonalJoinBound : Prop := ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → ∃ C : ℕ, C ≤ GrowthBounds.E 1 R₀ ∧
  ∀ (P : Set ℂ) (ρ Y : ℝ) (t : ℂ) (k : ℕ), P.Finite → P.Nonempty → IsWellSeparated P ρ → 1 ≤ Y →
  (P.ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → t ∈ squareThickening P ρ → C * Y ^ 2 ≤ k → RelChain (IsNearPair P) k t 0
def CoverPathMonodromyBounds : Prop := ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → ∃ C : ℕ, C ≤ GrowthBounds.E 2 R₀ ∧
  ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)) (b o : d → ℂ) (ρ Y : ℝ), IsEquivariantSheetCover h S Γ → IsBasedInDomain S → (hPrimeCase h b o).Finite →
  (hPrimeCase h b o).Nonempty → IsWellSeparated (hPrimeCase h b o) ρ → 1 ≤ Y → ((hPrimeCase h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  IsFiniteUpToGroup Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (valuation_condition_algebraic_iff S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : SubmoduleReindexing g) (k : ℕ), a.IsAnalyticDisc ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | RelChain IntegralAdjoints k a (a.map (act5 γ.1))} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', RelChain IntegralAdjoints k a a' ∧ a'.β a'.c = act5 γ q.1

end Siegel2.uniformHeightOrSubspace
