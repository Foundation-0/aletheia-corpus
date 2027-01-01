import Ising.Shared.Analysis.Convergence.RadiusPos
import Ising.Shared.Analysis.Convergence.RadiusLeOne
import Ising.Shared.Analysis.Convergence.RadiusAlgebraic

/-!
# The radius of convergence of the isotropic series, and the reduction of the target to it
-/

namespace Ising3D

/-- The radius of convergence of the isotropic high-temperature series `p`, as a real number. -/
noncomputable def htRadius : ℝ := (cSeries isotropicSeries).radius.toReal

/-- The radius of convergence is a finite positive number: `1/200 ≤ R ≤ 1`. -/
theorem htRadius_mem_Icc : htRadius ∈ Set.Icc (1 / 200 : ℝ) 1 := by
  have h1 := ofReal_le_radius_isotropicSeries
  have h2 := radius_isotropicSeries_le_one
  have htop : (cSeries isotropicSeries).radius ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h2
  constructor
  · have := ENNReal.toReal_mono htop h1
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  · have := ENNReal.toReal_mono ENNReal.one_ne_top h2
    simpa [htRadius] using this

/-- The radius of convergence, as an extended nonnegative real, is `htRadius`. -/
theorem radius_eq_ofReal_htRadius :
    (cSeries isotropicSeries).radius = ENNReal.ofReal htRadius :=
  (ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top radius_isotropicSeries_le_one)).symm

/-- If `p` is D-finite, its radius of convergence is an algebraic number. -/
theorem isAlgebraic_htRadius_of_isDFinite
    (hD : IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)) :
    IsAlgebraic ℚ htRadius :=
  isAlgebraic_radius_of_isDFinite isotropicSeries hD htRadius
    (lt_of_lt_of_le (by norm_num) htRadius_mem_Icc.1) radius_eq_ofReal_htRadius

/-- **The target reduced to one arithmetic statement.** If the radius of convergence of the
isotropic high-temperature series is transcendental, the series is not D-finite. -/
theorem isotropicSeries_not_isDFinite_of_transcendental_htRadius
    (hT : Transcendental ℚ htRadius) :
    ¬ IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) :=
  fun hD ↦ hT (isAlgebraic_htRadius_of_isDFinite hD)

end Ising3D
