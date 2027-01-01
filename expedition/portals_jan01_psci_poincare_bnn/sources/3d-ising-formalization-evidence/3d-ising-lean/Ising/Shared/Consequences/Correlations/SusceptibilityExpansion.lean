import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.IsingMinimal
import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.IsingGSeries
import Ising.Shared.Criticality.Peierls.Critical
import Ising.Shared.Criticality.Susceptibility.GermDFinite

/-!
# The local expansion of a D-finite susceptibility at `v_c`: statement C32

The high-temperature germ `suscGerm` of the susceptibility in the variable `v = tanh β` has
integer coefficients bounded by `27 · 20^k`, so it is a G-series
(`ack_ising_gseries_suscGerm`). If `χ` is D-finite over `ℂ(v)`, the germ is a D-finite power
series (`suscGerm_isDFinite_of_susceptibilityDFinite`, using `β_c > 0`), and `χ ∘ artanh` is
its real-analytic continuation along `[0, v_c)` (`suscGerm_exists_continuation`). Then
`ack_ising_hasRationalLocalExpansion` (André–Chudnovsky–Katz plus the local theory at a
regular singular point) gives the expansion to the left of `v_c = tanh β_c`.
-/

open Filter Topology

namespace Ising3D

/-- **C32** (Theorem W1 (b)): if `χ` is D-finite over `ℂ(v)`, then near `v_c` the physical
branch is a finite sum `Σ (v_c - v)^λ log^k(v_c - v) h_{λ,k}(v)` with `λ ∈ ℚ`. -/
theorem susceptibility_dfinite_local_expansion (h : SusceptibilityDFinite) :
    HasRationalLocalExpansion susceptibilityOfTanh (Real.tanh criticalCoupling) := by
  have hc : 0 < criticalCoupling := criticalCoupling_pos
  have hv : 0 < Real.tanh criticalCoupling := suscGerm_tanh_pos hc
  obtain ⟨g, hg, hgerm, hgeq⟩ := suscGerm_exists_continuation susceptibilityOfTanh_analyticOnNhd
  refine ack_ising_hasRationalLocalExpansion_congr ?_
    (ack_ising_hasRationalLocalExpansion suscGerm ack_ising_gseries_suscGerm
      (suscGerm_isDFinite_of_susceptibilityDFinite hc h) _ hv g hg hgerm)
  filter_upwards [Ioo_mem_nhdsLT hv] with v hv'
  exact (hgeq (Set.mem_Ici.mpr hv'.1.le)).symm

end Ising3D
