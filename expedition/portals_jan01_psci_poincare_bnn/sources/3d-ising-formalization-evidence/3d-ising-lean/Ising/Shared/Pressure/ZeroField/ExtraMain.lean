import Ising.Shared.Pressure.ZeroField.ExtraCycles
import Ising.Shared.Pressure.ZeroField.ExtraSectors
import Ising.Shared.Pressure.ZeroField.ExtraThermal
import Ising.Shared.Pressure.ZeroField.ExtraSecond
import Ising.Shared.Pressure.ZeroField.ExtraShell
import Ising.Shared.Pressure.ZeroField.ExtraBlockWeight

/-!
# Zero-field reductions: the remaining parts of the upstream claims (summary)

Complements to the zero-field module `ZeroField*.lean` (see `ZeroFieldMain.lean`): the parts of
the upstream claims ZF-CYCLE-v1, ZF-ENDPOINT-v3 and RG-SECOND-v1 that were not in its locked
skeleton. Free boxes are the library's `box`, periodic tori are `InfraSite L = (ℤ/L)³` with bond
set `infraEdges L`, `N = L³`. All statements are proved (no placeholders).

## ZF-CYCLE-v1, `ZeroFieldExtraCycles.lean` and `ZeroFieldExtraSectors.lean`

* Sharpened ranges (`L ≥ 3` instead of `L ≥ 4`): `zeroFieldExtra_cycle_dims`,
  `zeroFieldExtra_sector_bounds` (ZF4), `zeroFieldExtra_sector_pressure` (ZF5),
  `zeroFieldExtra_gauge_eq_W0` (G2, `h = 0`), `zeroFieldExtra_gauge_bounds` (G4).
* All tori: `zeroFieldExtra_torus_pressure_tendsto` (and
  `zeroFieldExtra_torus_pressure_tendsto_of` along arbitrary sequences of sides): the torus
  pressure converges to `ψ(K)` as `L → ∞`, every real `K`; `zeroFieldExtra_gauge_duality` (G5).
* Winding sectors: `zeroFieldExtra_Wsec` (`W_h`), `zeroFieldExtra_Wsec_congr` (independence of
  the representative), `zeroFieldExtra_Wsec_le_W0` and `zeroFieldExtra_sector_le`
  (`0 ≤ W_h ≤ W₀` on `[0, 1]`), `zeroFieldExtra_sector_decomposition` (`W = Σ_{h ∈ F₂³} W_h`),
  `zeroFieldExtra_mem_triv_iff_wind`, `zeroFieldExtra_rep_add_mem_iff` (the eight classes).
* Gauge sectors: `zeroFieldExtra_gauge_eq_Wsec` (G2 for every sector), `zeroFieldExtra_gauge_sum`
  (G3), `zeroFieldExtra_gauge_energy` (G6).
* Reciprocity (ZF3): `zeroFieldExtra_W_reciprocal` (`W(t) = t^{3N} W(1/t)`),
  `zeroFieldExtra_Wpoly_reflect`; bipartite parity (ZF2): `zeroFieldExtra_wt_even`,
  `zeroFieldExtra_W_eq_Q`, `zeroFieldExtra_pressure_eq_Q`, `zeroFieldExtra_Q_reciprocal`.

## ZF-ENDPOINT-v3, `ZeroFieldExtraThermal.lean`

* (E6): `zeroFieldExtra_pressure_eq_gas`, `zeroFieldExtra_mag_hasDerivAt`,
  `zeroFieldExtra_density_eq` (`ρ_Λ(z) = z F_{K,Λ}'(z) = (1 - m_Λ(K, h))/2`, `z = e^{-2h}`),
  `zeroFieldExtra_mag_zero`, `zeroFieldExtra_density_half`.
* (E4) on tori: `zeroFieldExtra_torus_deriv_tendsto` (`p_L'(K) → ψ'(K)` at every
  differentiability point), `zeroFieldExtra_torus_thermal_ae`,
  `zeroFieldExtra_torus_thermal_integral` (`ψ(K) = log 2 + ∫₀ᴷ U_tor`),
  `zeroFieldExtra_torus_thermal` (assembly), `zeroFieldExtra_torus_thermal_exists` (the
  wording of the source), `zeroFieldExtra_torus_deriv_bounds` (`0 ≤ p_L' ≤ 3`).

## RG-SECOND-v1, `ZeroFieldExtraSecond.lean`, `ZeroFieldExtraShell.lean` and
`ZeroFieldExtraBlockWeight.lean`

* `zeroFieldExtra_second_elimination`: `Z_L(K) = Σ_{τ_R} Π_{x ∈ C} W_{K,x}(τ_R)` on tori with
  `12 ∣ L`; `zeroFieldExtra_block_bijOn`, `zeroFieldExtra_card_code`, `zeroFieldExtra_card_rest`
  (`|C| = N/12`, `|R| = 5N/12`, `6|C| = |B|`).
* `zeroFieldExtra_Wsecond_zero` (`W_0 = 128`), `zeroFieldExtra_second_uniform`
  (`Z_L = 2^N E_{uniform}[Π w]`), `zeroFieldExtra_second_pressure_finite`,
  `zeroFieldExtra_second_pressure` (`ψ = (7/12) log 2 + (5/12) p_R`).
* `zeroFieldExtra_shell_card` (18 distinct exterior sites), `zeroFieldExtra_shell_subset`,
  `zeroFieldExtra_field_congr`, `zeroFieldExtra_field_axial_diag`, `zeroFieldExtra_field_mem`,
  `zeroFieldExtra_field_incidence`, `zeroFieldExtra_incidence` (incidence `4, 3, 4, 3, 4`),
  `zeroFieldExtra_incidence_weighted`.
* Exact forms of the block weight: `zeroFieldExtra_Wsecond_poly` (polynomial form),
  `zeroFieldExtra_Wsecond_hist` (histogram form), `zeroFieldExtra_Wsecond_perm`,
  `zeroFieldExtra_Wsecond_neg` (symmetries).
-/
