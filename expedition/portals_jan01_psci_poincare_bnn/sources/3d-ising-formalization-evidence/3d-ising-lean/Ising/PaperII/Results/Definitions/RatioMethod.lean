import Ising.PaperII.Results.Definitions.Model

/-!
# Challenge, Part I, section 21: the ratio method for a general sequence

A verbatim copy of section 21 of Part I of `IsingGaloisPressure/Challenge.lean` (checked by
`IsingGaloisPressure/compare.py`), used by C79 and C80.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-! ## 21. The ratio method for a general sequence (section 8.3 and appendix D.1; C79, C80)

The modified ratio approximant (eq:modified-ratio) of section 18 is built from the coefficients
`c_r` of `χ₂` (`modRatio`); here it is defined for any real sequence, to state what the paper says
about sequences of the form `C v_c^{-r} r^{γ-1}`. -/

/-- `ℓ_r = log(c_{r-2}²/(c_r c_{r-4}))` for a sequence `c`. -/
def ellOf (c : ℕ → ℝ) (r : ℕ) : ℝ := Real.log (c (r - 2) ^ 2 / (c r * c (r - 4)))

/-- `s_r = (ℓ_r⁻¹ + ℓ_{r-1}⁻¹)/2` for a sequence `c`. -/
def sOf (c : ℕ → ℝ) (r : ℕ) : ℝ := ((ellOf c r)⁻¹ + (ellOf c (r - 1))⁻¹) / 2

/-- The first factor of (eq:modified-ratio), `(c_{r-2} c_{r-3}/(c_r c_{r-1}))^{1/4}` (positive
fourth root). -/
def ratioRootOf (c : ℕ → ℝ) (r : ℕ) : ℝ :=
  (c (r - 2) * c (r - 3) / (c r * c (r - 1))) ^ (1 / 4 : ℝ)

/-- The second factor of (eq:modified-ratio), `exp[(s_r + s_{r-2})/(2 s_r (s_r - s_{r-2}))]`. -/
def ratioExpOf (c : ℕ → ℝ) (r : ℕ) : ℝ :=
  Real.exp ((sOf c r + sOf c (r - 2)) / (2 * sOf c r * (sOf c r - sOf c (r - 2))))

/-- The modified ratio approximant (eq:modified-ratio) of a sequence `c`. -/
def modRatioOf (c : ℕ → ℝ) (r : ℕ) : ℝ := ratioRootOf c r * ratioExpOf c r

end IsingGalois
