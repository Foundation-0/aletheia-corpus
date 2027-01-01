import Ising.Shared.ClosedForms.Onsager.Log
import Ising.Shared.ClosedForms.Onsager.ODECount
import Ising.Shared.ClosedForms.Onsager.ODEResidue

/-!
# Onsager-type series satisfy an ordinary equation in each Euler operator

For an Onsager-type series `F` in `n` couplings and any coupling index `j`, there is a nonzero
family `c_{α,k}` with `Σ c_{α,k} t^α δ_j^k F = 0`: an ordinary linear differential equation in
the single Euler operator `δ_j = t_j ∂/∂t_j` with polynomial coefficients in all couplings.

The proof is that of `onsager_eulerAnnihilated_of_type` with the operator family restricted to
`t^α δ_j^k ∂_z^γ`: `δ_j F` is the torus mean of a rational series `g`
(`onsager_euler_of_type`), the torus mean of `g` is the residue of `z^{-1} g`, a nonzero
restricted combination annihilates `z^{-1} g` (`onsager_ode_count_exists`: `(N + 1)^{n+1+m}`
operators against a window of dimension `O(N^{n+m})`), the residue step keeps the restricted
form (`onsager_ode_residue`), and an equation for `δ_j F` is one for `F`
(`onsager_ode_of_euler`).
-/

namespace Ising3D

/-- **One-operator bridge.** An Onsager-type series `F` in `n` couplings satisfies, for every
coupling index `j`, a nonzero ordinary linear differential equation
`Σ_{α, k} c_{α,k} t^α δ_j^k F = 0` in the single Euler operator `δ_j = t_j ∂/∂t_j` with
polynomial coefficients. -/
theorem onsager_ode_of_type {n : ℕ} {F : MvPowerSeries (Fin n) ℂ} (hF : OnsagerType F)
    (j : Fin n) : onsager_ode_Annihilated j F := by
  obtain ⟨m, g, hg, hFg⟩ := onsager_euler_of_type hF j
  obtain ⟨c, hc, hcg⟩ := onsager_ode_count_exists j (onsager_isRat_zInv hg)
  have h := onsager_ode_residue j hc hcg
  rw [onsager_residue_zInv, ← hFg] at h
  exact onsager_ode_of_euler j h

end Ising3D
