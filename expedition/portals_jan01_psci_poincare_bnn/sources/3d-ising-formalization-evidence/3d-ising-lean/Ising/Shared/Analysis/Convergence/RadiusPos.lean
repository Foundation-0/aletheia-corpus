import Ising.Shared.Pressure.Convergence.IsoCoeffBound
import Ising.Shared.Analysis.Convergence.RadiusOfBound

/-!
# The isotropic series has positive radius of convergence
-/

namespace Ising3D

/-- The radius of convergence of the isotropic high-temperature series is at least `1/200`. -/
theorem ofReal_le_radius_isotropicSeries :
    ENNReal.ofReal (1 / 200) ≤ (cSeries isotropicSeries).radius :=
  ofReal_le_radius_of_coeff_bound isotropicSeries abs_coeff_isotropicSeries_le

end Ising3D
