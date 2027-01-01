import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.IsingODE
import Ising.Shared.Criticality.Peierls.Critical

/-!
# A reduction of the main target to the local behaviour at `t_c`

With the Peierls bound `0 < β_c`, Ott's theorem and the André–Chudnovsky–Katz theorem over `ℚ`
together with the local theory at a regular singular point, D-finiteness of the isotropic
high-temperature series forces the physical reduced pressure to have, to the left of `t_c`, a
finite expansion `Σ (t_c - t)^λ log^k(t_c - t) h_{λ,k}(t)` with rational exponents `λ` and
`h_{λ,k}` analytic at `t_c`. Hence the series is not D-finite as soon as no such expansion
exists — for instance if a critical exponent is irrational. No singularity hypothesis and no
transcendence hypothesis is needed.
-/

namespace Ising3D

/-- The critical point `t_c = tanh² β_c` is positive (Peierls: `0 < β_c`). -/
theorem criticalT_pos : 0 < criticalT := by
  have h : 0 < Real.tanh criticalCoupling := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr criticalCoupling_pos) (Real.cosh_pos _)
  exact pow_pos h 2

/-- If the isotropic high-temperature series is D-finite, then the physical reduced pressure
has a rational local expansion to the left of `t_c`. -/
theorem reducedPressure_hasRationalLocalExpansion_of_isDFinite
    (hD : IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries)) :
    HasRationalLocalExpansion reducedPressure criticalT :=
  ack_ising_reducedPressure_expansion criticalT_pos hD

/-- **Reduction of the main target to the local behaviour at `t_c`.** If the physical reduced
pressure has no rational local expansion to the left of `t_c`, then the isotropic
high-temperature series is not D-finite. -/
theorem isotropicSeries_not_isDFinite_of_not_hasRationalLocalExpansion
    (h : ¬ HasRationalLocalExpansion reducedPressure criticalT) :
    ¬ IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) :=
  fun hD ↦ h (reducedPressure_hasRationalLocalExpansion_of_isDFinite hD)

end Ising3D
