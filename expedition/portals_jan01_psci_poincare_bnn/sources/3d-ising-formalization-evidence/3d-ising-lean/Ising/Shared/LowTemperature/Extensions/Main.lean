import Ising.Shared.LowTemperature.Extensions.Comb
import Ising.Shared.LowTemperature.Extensions.PDE

/-!
# The low-temperature obstruction, supplements (`LT-EXTRA`)

Zero-field Ising model on `ℤ³`, plus boundary, couplings `K_x`, `K_y = K_z = K_⊥`,
`q = e^{-4K_x}`, `u = e^{-4K_⊥}`, `ρ = e^{-24}`, reduced pressure `F = lowTA_F`, `δ = u ∂/∂u`.

1. `lowTX_log_main`: the sums `ℓ_L` of the formal logarithms of `Ξ_L` are holomorphic
   logarithms of `Ξ_L` on the polydisc of radius `ρ` with `ℓ_L(0, 0) = 0`, and
   `L^{-3} ℓ_L → F` uniformly on every closed polydisc of radius `r < ρ`.
2. `lowTX_thermo_main`, `lowTX_full_main` (corollary `lt:cor:thermo`, analytic forms): `exp F`,
   every `δ^j F` and the transverse response `2 - 4 δF` satisfy no algebraic differential
   equation in `u` on any polydisc of radius `r ≤ ρ`; `∂/∂K_⊥` of the physical pressure is
   `2 - 4 δF`; the full pressure `𝒫 = -¼ log q - ½ log u + F` and the full partition function
   per site `𝒵 = exp 𝒫 = q^{-1/4} u^{-1/2} e^F` satisfy no algebraic differential equation in `u`
   on the slit polydisc.
3. `lowTX_slice_main` (corollary `lt:cor:slices`, analytic form): for `|q₀| < ρ`, `u ↦ F(q₀, u)`
   is the sum of the slice series on `|u| < ρ`, and for transcendental `q₀` it satisfies no
   algebraic differential equation over `ℂ(u)` on any disc of radius `r ≤ ρ`.
4. `lowTX_mixed_main`: `Θ = Σ_{m ≥ 2} c_m q^{d(m)} u^m` has the coefficient data of `f` (hence
   no algebraic differential equation in `u`) but satisfies the mixed linear PDE
   `(4θ - δ²)(4θ - δ² + 1) Θ = 0`, `θ = q ∂_q`.

The audit statements `comb_lowT_*` (`LowTExtraComb.lean`) are derived from these. Files:
`LowTExtraLog` (item 1), `LowTExtraExp`, `LowTExtraThermo` (item 2 on polydiscs),
`LowTExtraOneVar`, `LowTExtraSlice` (item 3), `LowTExtraSlit`, `LowTExtraSlitZ`,
`LowTExtraFull` (item 2 on the slit polydisc, via generic real slices), `LowTExtraPDE` (item 4).
-/

open Filter Topology

namespace Ising3D

/-- **Holomorphic logarithms and locally uniform convergence.** -/
theorem lowTX_log_main :
    (∀ L : ℕ, ∀ x ∈ lowTA_polydisc lowTA_rho, HasSum (fun e : Fin 2 →₀ ℕ ↦
        ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1)
        (lowTX_ell L x)) ∧
      (∀ L : ℕ, AnalyticOnNhd ℂ (lowTX_ell L) (lowTA_polydisc lowTA_rho)) ∧
      (∀ L : ℕ, lowTX_ell L (0, 0) = 0) ∧
      (∀ L : ℕ, ∀ x ∈ lowTA_polydisc lowTA_rho,
        Complex.exp (lowTX_ell L x) = MvPolynomial.aeval ![x.1, x.2] (lowT_Xi L)) ∧
      ∀ r : ℝ, 0 < r → r < lowTA_rho →
        TendstoUniformlyOn (fun (L : ℕ) (x : ℂ × ℂ) ↦ lowTX_ell L x / (L : ℂ) ^ 3) lowTA_F
          atTop (lowTX_closedPolydisc r) :=
  ⟨lowTX_hasSum_ell, lowTX_analytic_ell, lowTX_ell_zero, lowTX_exp_ell,
    lowTX_tendstoUniformlyOn⟩

/-- **Thermodynamic corollary, analytic forms.** -/
theorem lowTX_thermo_main :
    (∀ x ∈ lowTA_polydisc lowTA_rho, HasSum (fun e : Fin 2 →₀ ℕ ↦
        ((MvPowerSeries.coeff e lowTC_partition : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1)
        (Complex.exp (lowTA_F x))) ∧
      (∀ r : ℝ, 0 < r → r ≤ lowTA_rho →
        ¬ lowTA_ADEuOn (fun x ↦ Complex.exp (lowTA_F x)) r ∧
          ¬ lowTA_ADEuOrdOn (fun x ↦ Complex.exp (lowTA_F x)) r) ∧
      (∀ j : ℕ, ∀ r : ℝ, 0 < r → r ≤ lowTA_rho →
        ¬ lowTA_ADEuOn (lowTA_deltaU^[j] lowTA_F) r ∧
          ¬ lowTA_ADEuOrdOn (lowTA_deltaU^[j] lowTA_F) r) ∧
      (∀ r : ℝ, 0 < r → r ≤ lowTA_rho →
        ¬ lowTA_ADEuOn (fun x ↦ 2 - 4 * lowTA_deltaU lowTA_F x) r ∧
          ¬ lowTA_ADEuOrdOn (fun x ↦ 2 - 4 * lowTA_deltaU lowTA_F x) r) ∧
      ∀ Kx Kp : ℝ, 6 < Kx → 6 < Kp →
        HasDerivAt (fun K : ℝ ↦ (Kx : ℂ) + 2 * K +
            lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * K) : ℂ)))
          (2 - 4 * lowTA_deltaU lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ)))
          Kp ∧
        HasDerivAt (fun K : ℝ ↦ Kx + 2 * K +
            (lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * K) : ℂ))).re)
          (2 - 4 * (lowTA_deltaU lowTA_F
            ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ))).re) Kp :=
  ⟨fun x hx ↦ by simpa only [lowTX_coeff_map] using (lowTX_DSOn_partition x hx).2,
    lowTX_partition_not_ADEuOn, lowTX_jet_not_ADEuOn, lowTX_response_not_ADEuOn,
    fun Kx Kp hx hp ↦ ⟨lowTX_hasDerivAt_pressure Kx Kp hx hp,
      lowTX_hasDerivAt_pressure_re Kx Kp hx hp⟩⟩

/-- **Full pressure and full partition function per site.** -/
theorem lowTX_full_main :
    (∀ Kx Kp : ℝ, lowTX_pressure ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ)) =
        Kx + 2 * Kp + lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ))) ∧
      (∀ x ∈ lowTX_slit lowTA_rho, lowTX_partitionZ x =
        x.1 ^ (-(1 / 4) : ℂ) * x.2 ^ (-(1 / 2) : ℂ) * Complex.exp (lowTA_F x)) ∧
      (∀ x ∈ lowTX_slit lowTA_rho,
        lowTA_deltaU lowTX_pressure x = -(1 / 2) + lowTA_deltaU lowTA_F x) ∧
      (∀ x ∈ lowTX_slit lowTA_rho, lowTA_deltaU lowTX_partitionZ x =
        lowTX_partitionZ x * (-(1 / 2) + lowTA_deltaU lowTA_F x)) ∧
      ∀ r : ℝ, 0 < r → r ≤ lowTA_rho →
        ¬ lowTX_ADEuOnSet lowTX_pressure (lowTX_slit r) ∧
          ¬ lowTX_ADEuOnSet lowTX_partitionZ (lowTX_slit r) :=
  ⟨lowTX_pressure_phys, lowTX_partitionZ_cpow, lowTX_deltaU_pressure, lowTX_deltaU_partitionZ,
    lowTX_full_not_ADEuOnSet⟩

/-- **Slices, analytic form.** -/
theorem lowTX_slice_main :
    (∀ q₀ : ℂ, ‖q₀‖ < lowTA_rho → ∀ v : ℂ, ‖v‖ < lowTA_rho →
      HasSum (fun m : ℕ ↦ PowerSeries.coeff m (lowTC_slice q₀) * v ^ m) (lowTA_F (q₀, v))) ∧
      ∀ q₀ : ℂ, ‖q₀‖ < lowTA_rho → Transcendental ℚ q₀ → ∀ r : ℝ, 0 < r → r ≤ lowTA_rho →
        ¬ lowTX_ADEOnDisc (fun v ↦ lowTA_F (q₀, v)) r ∧
          ¬ lowTX_ADEEulerOnDisc (fun v ↦ lowTA_F (q₀, v)) r :=
  ⟨fun q₀ hq v hv ↦ lowTX_hasSum_slice q₀ v hq hv,
    fun q₀ hq htr r hr hrρ ↦ lowTX_slice_not_ADEOnDisc q₀ hq htr r hr hrρ⟩

/-- **The mixed-PDE example.** -/
theorem lowTX_mixed_main :
    lowTX_heatOp (lowTX_heatOp lowTX_Theta + lowTX_Theta) = 0 ∧
      lowTX_heatOp (lowTX_heatOp (MvPowerSeries.X 0) + MvPowerSeries.X 0) ≠ 0 ∧
      (∀ a m : ℕ, MvPowerSeries.coeff (lowT_mono a m) lowTX_Theta =
        if 2 ≤ m ∧ a = lowT_d m then (if Even m then 1 else 2) else 0) ∧
      (∀ a m : ℕ, MvPowerSeries.coeff (lowT_mono a m) lowTX_Theta ≠ 0 →
        2 ≤ m ∧ a ≤ lowT_d m) ∧
      (∀ m : ℕ, 2 ≤ m → MvPowerSeries.coeff (lowT_mono (lowT_d m) m) lowTX_Theta =
        MvPowerSeries.coeff (lowT_mono (lowT_d m) m) lowT_freeEnergy) ∧
      ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) lowTX_Theta) :=
  ⟨lowTX_heat_Theta, lowTX_heatOp_X_zero, lowTX_coeff_Theta_mono, lowTX_Theta_van,
    lowTX_Theta_top, lowTX_Theta_not_ADEu⟩

end Ising3D
