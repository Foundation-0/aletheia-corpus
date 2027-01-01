import Ising.Shared.Pressure.ZeroField.Endpoint
import Ising.Shared.Pressure.ZeroField.Decimation
import Ising.Shared.Pressure.ZeroField.Second
import Ising.Shared.Pressure.ZeroField.Loop

/-!
# Zero-field reductions: summary

The zero-field module of the upstream 3D Ising pressure package, for the nearest-neighbour
ferromagnetic Ising model on the simple cubic lattice at zero field. Free boxes are the
library's `box`, periodic tori are `InfraSite L = (ℤ/L)³` with bond set `infraEdges L`. All
statements below are proved (no placeholders); definitions are in `ZeroFieldDefs.lean`.

## Stage Z1, `ZeroFieldEndpoint.lean` (ZF-ENDPOINT-v3, free boxes)

* `zeroField_balanced_bounds` (E1), `zeroField_balanced_log_bounds` (E3),
  `zeroField_balanced_tendsto` (E2): the partition function of the double cube restricted to
  total spin zero has the pressure `ψ(K)`.
* `zeroField_U_bounds_mono`, `zeroField_thermal_integral` (E4): `ψ(K) = log 2 + ∫₀ᴷ U` with `U`
  the energy density of the free infinite-volume state, `0 ≤ U ≤ 3`, `U` nondecreasing.
* `zeroField_deriv_eq_U`, `zeroField_box_deriv_tendsto`, `zeroField_U_eq_three_twoPoint`:
  `ψ' = U` at every differentiability point and almost everywhere, the box energy densities
  converge to `ψ'`, and `U = 3 ⟨σ₀ σ_{e₁}⟩`.
* `zeroField_endpoint_density` (E7): `ρ(1⁻) = (1 - M₊)/2` for the high-field scalar.

## Stage Z2, `ZeroFieldTorus.lean` (torus basics)

* `zeroField_torus_pressure_tendsto`: the torus pressure is `ψ(K)` along even tori.
* `zeroField_torus_hasDerivAt`: `p_L' = 3 ⟨σ₀ σ_{e₁}⟩_L` on the torus (`L ≥ 3`).

## Stage Z3, `ZeroFieldDecimation.lean` (ZF-DECIMATE-v1)

* `zeroField_walsh` (D2), `zeroField_coeff_signs` (D5): the local Walsh expansion
  `log(2 cosh(K Σ s)) = c₀ + c₂ E₂ + c₄ E₄ + c₆ E₆` and the signs of its coefficients.
* `zeroField_decimation` (D1), `zeroField_decimation_oct` (D6), `zeroField_oct_pressure` (D7),
  `zeroField_decimation_deriv` (D8): exact elimination of the odd sublattice of an even torus.

## Stage Z4, `ZeroFieldCycleDims.lean` and `ZeroFieldCycles.lean` (ZF-CYCLE-v1)

* `zeroField_cycle_dims`: `dim C = 2N + 1`, `dim C_triv = 2N - 2`, `C_triv ≤ C` (the mod-2
  homology of the cubical 3-torus).
* `zeroField_code_shift_le` (FP), `zeroField_torusZ_eq_W` (ZF1), `zeroField_sector_bounds`
  (ZF4), `zeroField_sector_pressure` (ZF5): the high-temperature identity and the irrelevance of
  the winding sectors.
* `zeroField_gauge_eq_W0` (G2), `zeroField_gauge_duality` (G5): Ising–gauge duality of the bulk
  pressure, `ψ(K) = (3/2) log(sinh(2K)/2) + ψ_g(K*)`.

## Stage Z5, `ZeroFieldSecond.lean` (RG-SECOND-v1)

* `zeroField_code_unique`, `zeroField_Wsecond_eq`: the mod-12 code and the message form of the
  second-stage block weight.

## Stage Z6, `ZeroFieldLoop.lean` (LOOP-THERMAL-BRIDGE-v1)

* `zeroField_loop_bridge`: `⟨σ₀ σ_{e₁}⟩_L = t + (1 - t²) ω / t`, `ω = t W'(t) / (3N W(t))`.
-/
