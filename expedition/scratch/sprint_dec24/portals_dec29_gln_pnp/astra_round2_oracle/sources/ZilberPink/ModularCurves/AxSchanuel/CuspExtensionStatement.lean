import Mathlib
import ZilberPink.ModularCurves.AxSchanuel.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I.ArcEstimate

open Metric

def CuspExt : Prop :=
  ∀ (f : ℂ → ℂ) (K : ℝ), DifferentiableOn ℂ f UpperHalfPlaneSet₅ → (∀ u ∈ UpperHalfPlaneSet₅, f (u + 1) = f u) →
    (∀ u ∈ UpperHalfPlaneSet₅, |u.re| ≤ 1 → ‖f u‖ ≤ K) →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ ∀ u ∈ UpperHalfPlaneSet₅, g (ee u) = f u

end ZilberPinkModularCurves.I.ArcEstimate
