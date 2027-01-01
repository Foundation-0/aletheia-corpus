import Ising.PaperII.Results.Pressure.FieldSeriesAndRemainder

/-! # Nonzero-field derivatives and the right limit at zero -/

set_option autoImplicit false

noncomputable section

open Polynomial Filter Topology Metric
open scoped PowerSeries

namespace IsingGalois

/-- **C18 (Corollary 7.2).**
Magnetization is the field derivative at every nonzero field. Its right limit at
zero determines the asymptotics of the moments and the zero-field remainder. -/
theorem magnetization_and_zero_field_remainder (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (∀ h : ℝ, h ≠ 0 → HasDerivAt (pressure3D y) (magnetization y h) h) ∧
    Tendsto (magnetization y) (𝓝[>] 0) (𝓝 (spontaneousMag y)) ∧
    Tendsto (fun n : ℕ ↦ Real.sqrt n * moment n y) atTop
      (𝓝 (spontaneousMag y / Real.sqrt Real.pi)) ∧
    Tendsto (fun N : ℕ ↦ Real.sqrt N * (truncatedPressure N y 0 - pressure3D y 0)) atTop
      (𝓝 (spontaneousMag y / Real.sqrt Real.pi)) := by
  refine ⟨?_, zero_field_remainder y hy0 hy1⟩
  intro h hh
  exact (magnetization_formula y hy0 hy1 h hh).2.differentiableAt.hasDerivAt

end IsingGalois

end
