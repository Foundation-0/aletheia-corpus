import Ising.Shared.MagneticField.Isotropic.Definitions

/-!
# The general model at low temperature: three couplings and a magnetic field (definitions)

The nearest-neighbour Ising model on `ℤ³` with couplings `K_0, K_1, K_2` in the three directions
and a magnetic field `h`, with plus spins outside the cube `Λ_L = [0, L)³`. Put `μ = e^{-2h}`
and `q_d = e^{-4K_d}`. A configuration is its set `S ⊆ Λ_L` of minus spins; it costs `μ` per
site of `S` and `q_d` per two bonds of direction `d` with exactly one end in `S`:

`Z_L = exp((K_0 + K_1 + K_2)(L³ + L²) + hL³) Ξ_L(μ, q_0, q_1, q_2)`,
`Ξ_L = Σ_{S ⊆ Λ_L} μ^{|S|} q_0^{|∂_0 S|/2} q_1^{|∂_1 S|/2} q_2^{|∂_2 S|/2}`.

The variable `0` is `μ`; the variable `d + 1` is `q_d`. Setting `q_0 = q_1 = q_2 = w` gives the
isotropic model in a field of `IsoFldDefs`.
-/

open Filter Topology

namespace Ising3D

/-- The exponent `(|S|, |∂_0 S|/2, |∂_1 S|/2, |∂_2 S|/2)` of the weight of the minus set `S`. -/
noncomputable def genFld_expo (S : Finset Site) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 S.card + Finsupp.single 1 ((lowT_bdry 0 S).card / 2) +
    Finsupp.single 2 ((lowT_bdry 1 S).card / 2) + Finsupp.single 3 ((lowT_bdry 2 S).card / 2)

/-- `Ξ_L(μ, q_0, q_1, q_2) = Σ_{S ⊆ Λ_L} μ^{|S|} Π_d q_d^{|∂_d S|/2}`. -/
noncomputable def genFld_Xi (L : ℕ) : MvPolynomial (Fin 4) ℤ :=
  ∑ S ∈ (lowT_cube L).powerset, MvPolynomial.monomial (genFld_expo S) 1

/-- The formal logarithm `log Ξ_L ∈ ℚ[[μ, q_0, q_1, q_2]]`. -/
noncomputable def genFld_logXi (L : ℕ) : MvPowerSeries (Fin 4) ℚ :=
  (PowerSeries.log ℚ).subst
    ((MvPolynomial.map (Int.castRingHom ℚ) (genFld_Xi L) : MvPowerSeries (Fin 4) ℚ) - 1)

/-- The formal reduced pressure `f(μ, q_0, q_1, q_2)` of the general model: the coefficientwise
limit of `L^{-3} log Ξ_L`. -/
noncomputable def genFld_freeEnergy : MvPowerSeries (Fin 4) ℚ := fun e ↦
  limUnder atTop fun L : ℕ ↦ MvPowerSeries.coeff e (genFld_logXi L) / (L : ℚ) ^ 3

/-- The plus-boundary partition function of `Λ_L` with couplings `K_0, K_1, K_2` and field `h`:
`Σ_σ exp(Σ_{bonds meeting Λ_L} K_d σ_x σ_y + h Σ_{x ∈ Λ_L} σ_x)`, the spins outside `Λ_L` being
`+1`. -/
noncomputable def genFld_Z (L : ℕ) (K : Fin 3 → ℝ) (h : ℝ) : ℝ :=
  quickEvalHt_sum (lowT_cube L) (quickEvalHt_plusBonds (lowT_cube L)) K
    fun S ↦ Real.exp (h * ((L : ℝ) ^ 3 - 2 * S.card))

end Ising3D
