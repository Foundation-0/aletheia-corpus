import Ising.Shared.LowTemperature.Expansion.Definitions

/-!
# The isotropic model in a magnetic field at low temperature: definitions

The nearest-neighbour Ising model on `ℤ³` with one coupling `K` in every direction and a magnetic
field `h`, with plus spins outside the cube `Λ_L = [0, L)³`. Put `μ = e^{-2h}` and `w = e^{-4K}`.
A configuration is its set `S ⊆ Λ_L` of minus spins; it costs `μ` per site of `S` and `w` per
two bonds of `ℤ³` with exactly one end in `S`. So

`Z_L = exp(3K(L³ + L²) + hL³) Ξ_L(μ, w)`, `Ξ_L(μ, w) = Σ_{S ⊆ Λ_L} μ^{|S|} w^{|∂S|/2}`.

The variable `0` is `μ` and the variable `1` is `w`, so that the predicates
`lowT_SatisfiesADEu` and `lowT_SatisfiesADEuOrd` of `LowTDefs` (differentiation in the variable
`1`) express algebraic differential equations in the temperature variable `w`, with the field
variable `μ` as a parameter.

`isoFld_freeEnergy` is the coefficientwise limit of `L^{-3} log Ξ_L`. Written as
`Σ_m B_m(μ) w^m`, its coefficients are polynomials in `μ`, and the degree of `B_m` is bounded by
the largest number of sites enclosed by `2m` boundary bonds: `|S|² ≤ (|∂S|/6)³`
(Loomis–Whitney), with equality for cubes.
-/

open Filter Topology

namespace Ising3D

/-- `|∂S| / 2`: half the number of bonds of `ℤ³` with exactly one end in `S`. -/
def isoFld_half (S : Finset Site) : ℕ :=
  ((lowT_bdry 0 S).card + (lowT_bdry 1 S).card + (lowT_bdry 2 S).card) / 2

/-- `Ξ_L(μ, w) = Σ_{S ⊆ Λ_L} μ^{|S|} w^{|∂S|/2}`; the variable `0` is `μ = e^{-2h}`, the variable
`1` is `w = e^{-4K}`. -/
noncomputable def isoFld_Xi (L : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ S ∈ (lowT_cube L).powerset, MvPolynomial.X 0 ^ S.card * MvPolynomial.X 1 ^ isoFld_half S

/-- The formal logarithm `log Ξ_L = Σ_{k ≥ 1} (-1)^{k+1} (Ξ_L - 1)^k / k ∈ ℚ[[μ, w]]`. -/
noncomputable def isoFld_logXi (L : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  (PowerSeries.log ℚ).subst
    ((MvPolynomial.map (Int.castRingHom ℚ) (isoFld_Xi L) : MvPowerSeries (Fin 2) ℚ) - 1)

/-- The formal reduced pressure `f(μ, w)` of the isotropic model in a field: the coefficientwise
limit of `L^{-3} log Ξ_L`. -/
noncomputable def isoFld_freeEnergy : MvPowerSeries (Fin 2) ℚ := fun e ↦
  limUnder atTop fun L : ℕ ↦ MvPowerSeries.coeff e (isoFld_logXi L) / (L : ℚ) ^ 3

/-- The plus-boundary partition function of `Λ_L` with coupling `K` in every direction and field
`h`: `Σ_σ exp(K Σ_{bonds meeting Λ_L} σ_x σ_y + h Σ_{x ∈ Λ_L} σ_x)`, the spins outside `Λ_L` being
`+1`. The field term of the configuration with minus set `S` is `h (L³ - 2|S|)`. -/
noncomputable def isoFld_Z (L : ℕ) (K h : ℝ) : ℝ :=
  quickEvalHt_sum (lowT_cube L) (quickEvalHt_plusBonds (lowT_cube L)) (fun _ ↦ K)
    fun S ↦ Real.exp (h * ((L : ℝ) ^ 3 - 2 * S.card))

/-- The bound function `φ(m) = (m/3)^{3/2}` for the number of sites enclosed by `2m` boundary
bonds. -/
noncomputable def isoFld_phi (m : ℕ) : ℝ := Real.sqrt ((m : ℝ) ^ 3 / 27)

end Ising3D
