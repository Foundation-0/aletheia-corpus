import Ising.Shared.MagneticField.Isotropic.AnSum
import Ising.Shared.MagneticField.Isotropic.Main
import Ising.Shared.LowTemperature.Analysis.Bridge

/-!
# The isotropic model in a magnetic field: the analytic form

The formal reduced pressure `f(μ, w)` of the isotropic model in a field converges on the polydisc
`|μ|, |w| < 1/1332` to a holomorphic function `F`; for `K > 2` and `h > 4` the pressure of the
model is `Ψ(K, h) = 3K + h + F(e^{-2h}, e^{-4K})`; and on every polydisc of radius
`r ≤ 1/1332`, `F` satisfies no algebraic differential equation in `w` with coefficients in
`ℂ[μ, w]`, for the Euler derivative `w ∂/∂w` or the ordinary derivative `∂/∂w`.
-/

open Filter Topology

namespace Ising3D

/-- **The isotropic model in a field, analytic form.** -/
theorem isoFld_analytic_main :
    (∀ x ∈ lowTA_polydisc isoFld_rho, HasSum (fun e : Fin 2 →₀ ℕ ↦
        ((MvPowerSeries.coeff e isoFld_freeEnergy : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1)
        (isoFld_F x)) ∧
      AnalyticOnNhd ℂ isoFld_F (lowTA_polydisc isoFld_rho) ∧
      (∀ K h : ℝ, 2 < K → 4 < h →
        isoFld_F ((Real.exp (-2 * h) : ℂ), (Real.exp (-4 * K) : ℂ)) =
          ((pressure (fun _ ↦ K) h - 3 * K - h : ℝ) : ℂ)) ∧
      (∀ r : ℝ, 0 < r → r ≤ isoFld_rho → ¬ lowTA_ADEuOn isoFld_F r) ∧
      (∀ r : ℝ, 0 < r → r ≤ isoFld_rho → ¬ lowTA_ADEuOrdOn isoFld_F r) := by
  have hDS : ∀ r : ℝ, r ≤ isoFld_rho →
      lowTA_DSOn (MvPowerSeries.map (algebraMap ℚ ℂ) isoFld_freeEnergy) isoFld_F r :=
    fun r hr x hx ↦ isoFld_DSOn_F x ⟨hx.1.trans_le hr, hx.2.trans_le hr⟩
  refine ⟨fun x hx ↦ ?_, lowTA_DSOn_analyticOnNhd isoFld_DSOn_F, isoFld_F_pressure,
    fun r hr hrρ h ↦ ?_, fun r hr hrρ h ↦ ?_⟩
  · have h := (isoFld_DSOn_F x hx).2
    simpa only [MvPowerSeries.coeff_map, eq_ratCast] using h
  · exact isoFld_formal_main.2.2.2.1 (lowTA_ADEu_of_ADEuOn hr (hDS r hrρ) h)
  · exact isoFld_formal_main.2.2.2.2 (lowTA_ADEuOrd_of_ADEuOrdOn hr (hDS r hrρ) h)

end Ising3D
