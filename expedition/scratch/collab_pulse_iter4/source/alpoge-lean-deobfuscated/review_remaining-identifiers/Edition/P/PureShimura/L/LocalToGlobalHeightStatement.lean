/- Reading edition
States that under the fiber package hypotheses, a coordinate ratio admits a nonzero
algebraic integer multiple of controlled size satisfying the valuation and archimedean
integrality bounds. It also records the parametrized dual determinant statement.
-/

import P.PureShimura.I.IntegralMultipleOfFiberRatio
import P.PureShimura.G.GaloisDualDeterminantStatement

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.H
open MvPolynomial W
open BoundedIntegralClosure (AlgebraicIntegers)

def IntegralScalingExists : Prop := ∀ e n, ∃ c : ℕ, ∀ (κ : Type) [Fintype κ] ω (j : Fin e → κ) o o' q (Q w : ℕ) (B : ℝ), Fintype.card κ ≤ n →
  AlgebraicGrowthData ω j o o' q Q w B → ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic ((Q + B + 2) ^ c) d ∧ HeightBoundedAtRoots q (ω ∘ j) ((Q + B + 2) ^ c) w (d * (ω o / ω o'))
def UniformPeriodBound : Prop := ∀ e, ∃ c, PeriodTranscendenceBound e c

end PureShimura2.ModelValuationsAndHeights.H
