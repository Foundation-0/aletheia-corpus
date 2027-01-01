import Ising.Shared.Foundations.PressureSeries
import Ising.Shared.Arithmetic.Integrality.EulerIntegral3

/-!
# Euler integrality of the isotropic series `p(t)`
-/

namespace Ising3D

/-- Renaming variables (along a map with finite fibres) commutes with substituting a
multivariate power series into a univariate power series. -/
theorem rename_subst_powerSeries {σ τ R : Type*} [CommRing R] (f : σ → τ)
    [Filter.TendstoCofinite f] {g : MvPowerSeries σ R} (hg : PowerSeries.HasSubst g)
    (φ : PowerSeries R) :
    MvPowerSeries.rename f (φ.subst g) = φ.subst (MvPowerSeries.rename f g) := by
  rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.rename_eq_subst, PowerSeries.subst_def,
    PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply (a := fun _ : Unit ↦ g)
      (PowerSeries.hasSubst_iff.mp hg) (MvPowerSeries.HasSubst.X_comp f)]

/-- The isotropic series has zero constant coefficient. -/
theorem constantCoeff_isotropicSeries : PowerSeries.constantCoeff isotropicSeries = 0 :=
  (MvPowerSeries.constantCoeff_rename _ _).trans constantCoeff_htFreeEnergy

/-- `exp p ∈ 1 + t ℤ⟦t⟧`: the exponential of the isotropic reduced pressure series has integer
coefficients. -/
theorem exp_isotropicSeries_integral :
    ∃ E : PowerSeries ℤ, PowerSeries.constantCoeff E = 1 ∧
      (PowerSeries.exp ℚ).subst isotropicSeries = PowerSeries.map (Int.castRingHom ℚ) E := by
  obtain ⟨F, hF1, hF⟩ := exp_htFreeEnergy_integral
  refine ⟨MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) F,
    (MvPowerSeries.constantCoeff_rename _ _).trans hF1, ?_⟩
  rw [isotropicSeries, ← rename_subst_powerSeries _
    (PowerSeries.HasSubst.of_constantCoeff_zero constantCoeff_htFreeEnergy), hF,
    MvPowerSeries.rename_map]
  rfl

end Ising3D
