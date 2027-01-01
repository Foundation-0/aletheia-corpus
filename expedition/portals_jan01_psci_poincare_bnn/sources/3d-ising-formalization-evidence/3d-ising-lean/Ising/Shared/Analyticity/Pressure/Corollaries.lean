import Ising.Shared.Consequences.Correlations.Ott

/-!
# Reductions of the main target after the analyticity of the pressure

With `ott_analyticOnNhd_reducedPressure` proved, the conditional reduction of
`PhysicalReduction.lean` no longer needs the analyticity hypothesis: the isotropic series is not
D-finite as soon as the high-temperature germ is singular at `t_c` (`H-sing_L`) and `t_c` is
transcendental; and `H-sing_L` follows from a divergent energy-energy sum at `β_c`.
-/

namespace Ising3D

/-- If the high-temperature germ cannot be continued analytically across `t_c` and `t_c` is
transcendental, then the isotropic series is not D-finite. -/
theorem isotropicSeries_not_isDFinite_of_hSingL_of_transcendental (hsing : HSingL)
    (hT : Transcendental ℚ criticalT) :
    ¬ IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) :=
  isotropicSeries_not_isDFinite_of_hSingL_of_transcendental_criticalT
    ott_analyticOnNhd_reducedPressure hsing hT

/-- If the energy-energy correlations at `β_c` are not summable and `t_c` is transcendental,
then the isotropic series is not D-finite. -/
theorem isotropicSeries_not_isDFinite_of_energyDivergence_of_transcendental
    (h : EnergyDivergence) (hT : Transcendental ℚ criticalT) :
    ¬ IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) :=
  isotropicSeries_not_isDFinite_of_hSingL_of_transcendental (hSingL_of_energyDivergence h) hT

end Ising3D
