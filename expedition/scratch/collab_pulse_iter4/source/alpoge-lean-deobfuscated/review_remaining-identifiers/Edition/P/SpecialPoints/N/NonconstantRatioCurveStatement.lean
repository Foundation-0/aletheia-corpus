/- Reading edition
States that a rational function with uncountably many values on a constructible set admits
a holomorphic disc inside the set along which the ratio has nonzero derivative.
-/

import P.SpecialPoints.T.ThetaCoordinateTransferCriteria

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Closure3
open MvPolynomial Metric

def nonconstantRatioHasCurve : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) (P Q : MvPolynomial σ ℂ), ScaleAtLeast65536 R → coeffBound2 R S →
  ¬ {z | ∃ b, S b ∧ eval b Q ≠ 0 ∧ z * eval b Q = eval b P}.Countable →
  ∃ c : ℂ → σ → ℂ, DifferentiableOn ℂ c (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, S (c t)) ∧ eval (c 0) Q ≠ 0 ∧
    deriv (fun t => eval (c t) P / eval (c t) Q) 0 ≠ 0
def CoordinateDependenceReduction : Prop := UniformHomogeneousDependence → coordinateDependenceTransfer

end PureShimuraBounds2.Closure3
