import Verification.Statements.PaperII.Model

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-- A germ records behavior near `t = 0`. Here `∃ᶠ h in atTop` means agreement at
arbitrarily large positive fields. C16 proves equivalence to equality near zero.
Equality on the whole disk requires holomorphy there. -/
def IsExactPressureGerm (y : ℝ) (F : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ F 0 ∧ ∃ᶠ h : ℝ in atTop,
    F ((Real.exp (-2 * h) : ℝ) : ℂ) = ((pressure3D y h - 3 * couplingOf y - h : ℝ) : ℂ)

end IsingGalois
