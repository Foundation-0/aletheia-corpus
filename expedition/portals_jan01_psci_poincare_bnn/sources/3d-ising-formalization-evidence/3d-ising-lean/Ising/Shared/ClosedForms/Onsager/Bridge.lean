import Ising.Shared.ClosedForms.Onsager.Log
import Ising.Shared.ClosedForms.Onsager.Count
import Ising.Shared.ClosedForms.Onsager.Residue
import Ising.Shared.ClosedForms.Onsager.Parity

/-!
# Onsager-type series satisfy a linear partial differential equation

For `n ≥ 1` couplings, an Onsager-type series `F` is annihilated by a nonzero linear partial
differential operator with polynomial coefficients: `δ_0 F` is the torus mean of a rational
series `g` (`onsager_euler_of_type`), the torus mean of `g` is the residue of `z^{-1} g`
(`onsager_residue_zInv`), a nonzero combination of operator monomials annihilates `z^{-1} g`
(`onsager_count_exists`), and the residue step turns it into an equation for the residue
(`onsager_eulerAnnihilated_residue`); finally an equation for `δ_0 F` is one for `F`.
-/

namespace Ising3D

/-- **Bridge.** An Onsager-type series in `n ≥ 1` couplings is annihilated by a nonzero linear
partial differential operator with polynomial coefficients. -/
theorem onsager_eulerAnnihilated_of_type {n : ℕ} (hn : 0 < n) {F : MvPowerSeries (Fin n) ℂ}
    (hF : OnsagerType F) : onsager_EulerAnnihilated F := by
  obtain ⟨m, g, hg, hFg⟩ := onsager_euler_of_type hF ⟨0, hn⟩
  obtain ⟨c, hc, hcg⟩ := onsager_count_exists hn (onsager_isRat_zInv hg)
  have h := onsager_eulerAnnihilated_residue hc hcg
  rw [onsager_residue_zInv, ← hFg] at h
  exact onsager_eulerAnnihilated_of_euler _ h

end Ising3D
