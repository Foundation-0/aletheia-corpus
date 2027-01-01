import Ising.Shared.LowTemperature.Analysis.AnalyticObstruction
import Ising.Shared.LowTemperature.Expansion.Corollary

/-!
# The low-temperature obstruction, supplements: definitions (`LT-EXTRA`)

Objects for the statements of `LowTExtraMain.lean`, which complete the analytic part of the
low-temperature section (locally uniform convergence, analytic forms of the thermodynamic and the
slice corollaries, the mixed-PDE example). `q = e^{-4K_x}`, `u = e^{-4K_⊥}`, `ρ = e^{-24}`.

* `lowTX_ell L`: the sum `ℓ_L(q, u) = Σ_e [q^{e₀} u^{e₁}] log Ξ_L · q^{e₀} u^{e₁}` of the formal
  logarithm of the partition polynomial `Ξ_L`.
* `lowTX_closedPolydisc r = {|q|, |u| ≤ r}`; `lowTX_slit r`: the points of the open polydisc of
  radius `r` with `q, u ∉ (-∞, 0]`.
* `lowTX_pressure = -¼ log q - ½ log u + F` (full pressure, principal branches) and
  `lowTX_partitionZ = exp ∘ lowTX_pressure` (full partition function per site).
* `lowTX_ADEuOnSet G S`: a nonzero polynomial with coefficients in `ℂ[q, u]` vanishes on the
  Euler jets `G, δG, δ²G, …` (`δ = u ∂/∂u`, `q` fixed) at every point of `S`.
* One variable: `lowTX_theta g = v g'(v)`; `lowTX_ADEOnDisc g r` and `lowTX_ADEEulerOnDisc g r`:
  `g` satisfies an algebraic differential equation over `ℂ(v)` on the disc `|v| < r`, for `d/dv`
  and for `θ = v d/dv`.
* The mixed-PDE example `Θ = Σ_{m ≥ 2} c_m q^{d(m)} u^m` (`c_m = 1` for even, `2` for odd `m`),
  the formal operators `θ = q ∂_q`, `δ = u ∂_u` and `4θ - δ²`.
-/

open scoped Polynomial

namespace Ising3D

/-- `ℓ_L(q, u) = Σ_e [q^{e₀} u^{e₁}] log Ξ_L · q^{e₀} u^{e₁}`: the sum of the formal logarithm
of the partition polynomial `Ξ_L`. -/
noncomputable def lowTX_ell (L : ℕ) (x : ℂ × ℂ) : ℂ :=
  ∑' e : Fin 2 →₀ ℕ, ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1

/-- The closed polydisc `{(q, u) : |q| ≤ r, |u| ≤ r}`. -/
def lowTX_closedPolydisc (r : ℝ) : Set (ℂ × ℂ) := {x | ‖x.1‖ ≤ r ∧ ‖x.2‖ ≤ r}

/-- The slit polydisc: points of the open polydisc of radius `r` with `q, u ∉ (-∞, 0]`. -/
def lowTX_slit (r : ℝ) : Set (ℂ × ℂ) :=
  {x | x ∈ lowTA_polydisc r ∧ x.1 ∈ Complex.slitPlane ∧ x.2 ∈ Complex.slitPlane}

/-- The full pressure `𝒫 = -¼ log q - ½ log u + F(q, u)` (principal branches). -/
noncomputable def lowTX_pressure (x : ℂ × ℂ) : ℂ :=
  -(1 / 4) * Complex.log x.1 - (1 / 2) * Complex.log x.2 + lowTA_F x

/-- The full partition function per site `𝒵 = exp 𝒫`. -/
noncomputable def lowTX_partitionZ (x : ℂ × ℂ) : ℂ := Complex.exp (lowTX_pressure x)

/-- `G` satisfies an algebraic differential equation in `u` alone on the set `S`: a nonzero
polynomial with coefficients in `ℂ[q, u]` vanishes on the Euler jets `G, δG, δ²G, …` at every
point of `S`. -/
def lowTX_ADEuOnSet (G : ℂ × ℂ → ℂ) (S : Set (ℂ × ℂ)) : Prop :=
  ∃ P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ), P ≠ 0 ∧ ∀ x ∈ S,
    MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun a ↦ (lowTA_deltaU^[a] G) x) P = 0

/-- The Euler derivative `θg(v) = v g'(v)` of a function of one complex variable. -/
noncomputable def lowTX_theta (g : ℂ → ℂ) (v : ℂ) : ℂ := v * deriv g v

/-- `g` satisfies an algebraic differential equation over `ℂ(v)` on the disc `|v| < r`: a nonzero
polynomial with coefficients in `ℂ[v]` vanishes on `g, g', g'', …` throughout the disc. -/
def lowTX_ADEOnDisc (g : ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ P : MvPolynomial ℕ ℂ[X], P ≠ 0 ∧ ∀ v : ℂ, ‖v‖ < r →
    MvPolynomial.eval₂ (Polynomial.evalRingHom v) (fun a ↦ (deriv^[a] g) v) P = 0

/-- The same as `lowTX_ADEOnDisc` with the Euler derivative `θ = v d/dv`. -/
def lowTX_ADEEulerOnDisc (g : ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ P : MvPolynomial ℕ ℂ[X], P ≠ 0 ∧ ∀ v : ℂ, ‖v‖ < r →
    MvPolynomial.eval₂ (Polynomial.evalRingHom v) (fun a ↦ (lowTX_theta^[a] g) v) P = 0

/-- The mixed-PDE example `Θ = Σ_{m ≥ 2} c_m q^{d(m)} u^m`, `c_m = 1` for even and `2` for odd
`m`. -/
noncomputable def lowTX_Theta : MvPowerSeries (Fin 2) ℚ := fun e ↦
  if 2 ≤ e 1 ∧ e 0 = lowT_d (e 1) then (if Even (e 1) then 1 else 2) else 0

/-- The formal Euler derivative `θ = q ∂_q` in the first variable. -/
noncomputable def lowTX_thetaQ (G : MvPowerSeries (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ :=
  MvPowerSeries.X 0 * MvPowerSeries.pderiv 0 G

/-- The formal Euler derivative `δ = u ∂_u` in the second variable. -/
noncomputable def lowTX_deltaV (G : MvPowerSeries (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ :=
  MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G

/-- The operator `4θ - δ²`. -/
noncomputable def lowTX_heatOp (G : MvPowerSeries (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ :=
  4 * lowTX_thetaQ G - lowTX_deltaV (lowTX_deltaV G)

end Ising3D
