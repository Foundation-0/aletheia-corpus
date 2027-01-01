import Ising.Shared.LowTemperature.Expansion.Definitions

/-!
# The low-temperature obstruction, analytic endpoint: definitions

Objects of the analytic endpoint `LT-ANALYTIC-MAIN` of contract `LT-ISING-FORMALIZATION-001`.

* `lowTA_rho = e^{-24}`: the radius of the polydisc on which the reduced pressure is holomorphic
  (`|q|, |u| < e^{-24}`, i.e. `K_x, K_⊥ > 6` on the physical branch).
* `lowTA_polydisc r = {(q, u) ∈ ℂ² : |q| < r, |u| < r}`.
* `lowTA_F (q, u) = Σ_e [q^{e₀} u^{e₁}] f · q^{e₀} u^{e₁}`: the sum of the formal reduced pressure
  `f = lowT_freeEnergy` (with its rational coefficients mapped to `ℂ`).
* `lowTA_deltaU G = u ∂G/∂u` and `lowTA_derivU G = ∂G/∂u`: the Euler and the ordinary derivative
  in `u`, with `q` held fixed, of a function of two complex variables.
* `lowTA_ADEuOn G r`: `G` satisfies an algebraic differential equation in `u` alone on the
  polydisc of radius `r`: a nonzero polynomial `P` in the jet variables `Y₀, Y₁, …` with
  coefficients in `ℂ[q, u]` has `P(q, u; G, δG, δ²G, …) = 0` at every point of the polydisc
  (rational coefficients in `ℂ(q, u)` reduce to this case by clearing denominators).
  `lowTA_ADEuOrdOn` is the same with `∂/∂u` in place of `δ`.
-/

namespace Ising3D

/-- The radius `ρ = e^{-24}` of the analytic polydisc. -/
noncomputable def lowTA_rho : ℝ := Real.exp (-24)

/-- The open polydisc `{(q, u) : |q| < r, |u| < r}` in `ℂ²`. -/
def lowTA_polydisc (r : ℝ) : Set (ℂ × ℂ) := {x | ‖x.1‖ < r ∧ ‖x.2‖ < r}

/-- The analytic reduced pressure: the sum `Σ_e [q^{e₀} u^{e₁}] f · q^{e₀} u^{e₁}` of the formal
reduced pressure `f = lowT_freeEnergy`. -/
noncomputable def lowTA_F (x : ℂ × ℂ) : ℂ :=
  ∑' e : Fin 2 →₀ ℕ, ((MvPowerSeries.coeff e lowT_freeEnergy : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1

/-- The Euler derivative `δG = u ∂G/∂u` in the second variable, the first one held fixed. -/
noncomputable def lowTA_deltaU (G : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ :=
  x.2 * deriv (fun u ↦ G (x.1, u)) x.2

/-- The ordinary derivative `∂G/∂u` in the second variable, the first one held fixed. -/
noncomputable def lowTA_derivU (G : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ :=
  deriv (fun u ↦ G (x.1, u)) x.2

/-- `G` satisfies an algebraic differential equation in `u` alone (for `δ = u ∂/∂u`) on the
polydisc of radius `r`: a nonzero polynomial with coefficients in `ℂ[q, u]` vanishes on the jets
`G, δG, δ²G, …` at every point of the polydisc. -/
def lowTA_ADEuOn (G : ℂ × ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧ ∀ x ∈ lowTA_polydisc r,
    MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun a ↦ (lowTA_deltaU^[a] G) x) P = 0

/-- The same as `lowTA_ADEuOn` with the ordinary derivative `∂/∂u`. -/
def lowTA_ADEuOrdOn (G : ℂ × ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧ ∀ x ∈ lowTA_polydisc r,
    MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun a ↦ (lowTA_derivU^[a] G) x) P = 0

end Ising3D
