import Ising.Shared.LowTemperature.Expansion.Definitions

/-!
# The two-dimensional Ising model in a magnetic field at low temperature: definitions

The nearest-neighbour Ising model on the square lattice with coupling `K` and magnetic field `h`,
with plus spins outside the square `[0, L)²`. The square lattice is realised as the plane `x = 0`
of `ℤ³` with coupling `0` in the direction `x`. Put `μ = e^{-2h}` and `w = e^{-4K}`. A
configuration is its set `S` of minus spins; it costs `μ` per site and `w` per two bonds of the
plane with exactly one end in `S`:

`Z_L = exp(2K(L² + L) + hL²) Ξ_L(μ, w)`, `Ξ_L(μ, w) = Σ_{S ⊆ [0,L)²} μ^{|S|} w^{|∂S|/2}`.

For a subset `S` of the plane, `lowT_B S` is half the number of bonds of the plane with exactly
one end in `S`. The variable `0` is `μ` and the variable `1` is `w`.
-/

open Filter Topology

namespace Ising3D

/-- The square `{0} × [0, L)²` in the plane `x = 0`. -/
def planeFld_square (L : ℕ) : Finset Site := lowT_prect 0 0 0 L L

/-- `Ξ_L(μ, w) = Σ_{S ⊆ [0,L)²} μ^{|S|} w^{|∂S|/2}` for the square lattice; the variable `0` is
`μ = e^{-2h}`, the variable `1` is `w = e^{-4K}`. -/
noncomputable def planeFld_Xi (L : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ S ∈ (planeFld_square L).powerset, MvPolynomial.X 0 ^ S.card * MvPolynomial.X 1 ^ lowT_B S

/-- The formal logarithm `log Ξ_L ∈ ℚ[[μ, w]]`. -/
noncomputable def planeFld_logXi (L : ℕ) : MvPowerSeries (Fin 2) ℚ :=
  (PowerSeries.log ℚ).subst
    ((MvPolynomial.map (Int.castRingHom ℚ) (planeFld_Xi L) : MvPowerSeries (Fin 2) ℚ) - 1)

/-- The formal reduced pressure `f(μ, w)` of the two-dimensional model in a field: the
coefficientwise limit of `L^{-2} log Ξ_L`. -/
noncomputable def planeFld_freeEnergy : MvPowerSeries (Fin 2) ℚ := fun e ↦
  limUnder atTop fun L : ℕ ↦ MvPowerSeries.coeff e (planeFld_logXi L) / (L : ℚ) ^ 2

/-- The plus-boundary partition function of the square `[0, L)²` with coupling `K` in the two
directions of the plane and field `h`: `Σ_σ exp(K Σ_{bonds meeting the square} σ_x σ_y +
h Σ_x σ_x)`, the spins outside the square being `+1`. The coupling in the direction normal to
the plane is `0`, so the bonds leaving the plane do not contribute. -/
noncomputable def planeFld_Z (L : ℕ) (K h : ℝ) : ℝ :=
  quickEvalHt_sum (planeFld_square L) (quickEvalHt_plusBonds (planeFld_square L)) ![0, K, K]
    fun S ↦ Real.exp (h * ((L : ℝ) ^ 2 - 2 * S.card))

end Ising3D
