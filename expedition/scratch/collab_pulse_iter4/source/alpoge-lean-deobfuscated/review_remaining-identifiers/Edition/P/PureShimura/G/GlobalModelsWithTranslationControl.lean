/- Reading edition
Defines valuation rings arising from rule pieces and states the existence of global chart
models whose adic reductions carry atlas data together with unit-preserving translation
control.
-/

import P.PureShimura.F.FrobeniusLiftModelAxioms
import P.PureShimura.U.UnitPreservingTranslationConditions
import P.PureShimura.F.FrobeniusAndCartanCoreStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.normProduct
open Matrix

def isRulePieceValuation {p : ℕ} (v : Place2 p) : Prop := ∃ u : Transfer4.RulePiece p, PadicFrobeniusLift.tailComplementSum u ∧ ∀ x, x ∈ v.V ↔ u.ν x ≤ 1
def globalModelTranslationStatement (S : Scheme2) : Prop := ∀ D c 𝔱, IsAdaptedSelfCentralizingSubspace D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : GradedPairingData) (l : ℕ) (H : Transfer4.WeightedLieData s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (GlobalChartModel (S.C D) s K N₀)), s.L = H.L ∧ FiniteGrowthAlgebra.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ FiniteIntegralCover (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : Place2 p, (∀ M ∈ coprimeLevelSet D.n p, IsFixedByInertia v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, ReductionSplitData v (S.C D) r (3 * m) c 𝔱 δ ∧
      (isRulePieceValuation v → ∃ 𝒜 Φ, FrobeniusLiftData v (S.C D) s H 𝒜 Φ 𝒢 c δ ∧ unitPreservingTranslation 𝒜 r (3 * m) c 𝔱))

end PureShimura2.normProduct
