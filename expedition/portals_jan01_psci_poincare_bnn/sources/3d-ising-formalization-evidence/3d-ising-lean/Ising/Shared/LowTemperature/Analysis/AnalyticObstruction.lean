import Ising.Shared.LowTemperature.Analysis.Limit
import Ising.Shared.LowTemperature.Analysis.Bridge

/-!
# The low-temperature obstruction: the analytic endpoint (`LT-ANALYTIC-MAIN`)

Zero-field Ising model on `ℤ³` with plus spins outside `Λ_L = [0, L)³`, couplings `K_x` and
`K_y = K_z = K_⊥`, `q = e^{-4K_x}`, `u = e^{-4K_⊥}`, `ρ = e^{-24}`. The reduced pressure
`F(q, u) = Σ_e [q^{e₀} u^{e₁}] f · q^{e₀} u^{e₁}` (`f = lowT_freeEnergy`, the formal reduced
pressure of `LT-FORMAL-MAIN`):

1. converges absolutely on the open polydisc `|q|, |u| < ρ`, with sum `F`;
2. is holomorphic there;
3. is the physical reduced pressure: for `K_x, K_⊥ > 6`,
   `L^{-3} log Z_L(K_x, K_⊥) → K_x + 2 K_⊥ + F(e^{-4K_x}, e^{-4K_⊥})`, `F` being real there;
4. satisfies no algebraic differential equation in `u` (with `q` held fixed, coefficients in
   `ℂ[q, u]`, equivalently in `ℂ(q, u)`) on any polydisc `|q|, |u| < r ≤ ρ`, for the Euler
   derivative `u ∂/∂u` and for `∂/∂u`.

The proof: zero-freeness of `Ξ_L` on the closed polydisc of radius `ρ` (contour gas and
Dobrushin's criterion, `LowTAnZeroFree`), coefficient bounds for `log Ξ_L` uniform after division
by `L³` (`LowTAnLogCoeff`), the coefficient limit of `LT-FORMAL-MAIN` with dominated convergence
(`LowTAnLimit`), and the transfer of an analytic relation to the formal series by termwise
differentiation and uniqueness of coefficients (`LowTAnBridge`), contradicting `lowT_formal_main`.
-/

open Filter Topology

namespace Ising3D

/-- **Analytic low-temperature obstruction.** -/
theorem lowTA_analytic_main :
    (∀ x ∈ lowTA_polydisc lowTA_rho, HasSum (fun e : Fin 2 →₀ ℕ ↦
        ((MvPowerSeries.coeff e lowT_freeEnergy : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1) (lowTA_F x)) ∧
      AnalyticOnNhd ℂ lowTA_F (lowTA_polydisc lowTA_rho) ∧
      (∀ Kx Kp : ℝ, 6 < Kx → 6 < Kp →
        Tendsto (fun L : ℕ ↦ Real.log (lowT_Z L Kx Kp) / (L : ℝ) ^ 3) atTop
          (𝓝 (Kx + 2 * Kp +
            (lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ))).re)) ∧
        (lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ))).im = 0) ∧
      (∀ r : ℝ, 0 < r → r ≤ lowTA_rho → ¬ lowTA_ADEuOn lowTA_F r) ∧
      (∀ r : ℝ, 0 < r → r ≤ lowTA_rho → ¬ lowTA_ADEuOrdOn lowTA_F r) := by
  have hDS : ∀ r : ℝ, r ≤ lowTA_rho →
      lowTA_DSOn (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) lowTA_F r :=
    fun r hr x hx ↦ lowTA_DSOn_F x ⟨hx.1.trans_le hr, hx.2.trans_le hr⟩
  refine ⟨fun x hx ↦ ?_, lowTA_analyticOnNhd_F, fun Kx Kp hx hp ↦
    ⟨lowTA_pressure_limit Kx Kp hx hp, lowTA_F_im _ _⟩, fun r hr hrρ h ↦ ?_,
    fun r hr hrρ h ↦ ?_⟩
  · have h := (lowTA_DSOn_F x hx).2
    simpa only [lowTA_coeff_map_freeEnergy] using h
  · exact lowT_formal_main.2.2.2.1 (lowTA_ADEu_of_ADEuOn hr (hDS r hrρ) h)
  · exact lowT_formal_main.2.2.2.2 (lowTA_ADEuOrd_of_ADEuOrdOn hr (hDS r hrρ) h)

end Ising3D
