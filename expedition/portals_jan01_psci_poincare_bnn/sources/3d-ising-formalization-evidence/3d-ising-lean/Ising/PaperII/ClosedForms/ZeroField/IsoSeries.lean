import Ising.PaperII.ClosedForms.ZeroField.AlgLog
import Ising.Shared.ClosedForms.Onsager.Isotropic

/-!
# The isotropic zero-field pressure series in one variable (stage NoGoB, part B1)

The pressure series `onsager_isoPressureSeries` of the general no-go theorem is a series in the
single coupling variable `t_0 = tanh K` of `Fin 1`. Renaming that variable to the variable of
`ℂ⟦z⟧` gives the pressure `P(z) = log 2 - (3/2) log(1 - z²) + p(z²)` of the library
(`artMerP`): `noGoB_iso_rename`.

The three ingredients are `noGoB_iso_logTerm` (the elementary term
`-(3/2) log(1 - z²) = Σ_{n ≥ 2 even} (3/n) zⁿ`), `noGoB_iso_rename_log` (renaming commutes with
the logarithm) and `noGoB_iso_rename_sq` (renaming `f(t_0², t_0², t_0²)` gives `p(z²)`).
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-- **The elementary term.** `-(3/2) log(1 - z²) = Σ_{n ≥ 2 even} (3/n) zⁿ` in `ℂ⟦z⟧`. -/
theorem noGoB_iso_logTerm :
    ((-(3 / 2 : ℂ)) • (PowerSeries.log ℂ).subst (-(PowerSeries.X : ℂ⟦X⟧) ^ 2) : ℂ⟦X⟧) =
      PowerSeries.mk (fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℂ) else 0) := by
  have h1 : PowerSeries.HasSubst (-(PowerSeries.X : ℚ⟦X⟧) ^ 2) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hX : PowerSeries.map (algebraMap ℚ ℂ) (-(PowerSeries.X : ℚ⟦X⟧) ^ 2) =
      -(PowerSeries.X : ℂ⟦X⟧) ^ 2 := by
    simp
  have h2 : PowerSeries.map (algebraMap ℚ ℂ)
      ((PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧) ^ 2) : ℚ⟦X⟧) =
        ((PowerSeries.log ℂ).subst (-(PowerSeries.X : ℂ⟦X⟧) ^ 2) : ℂ⟦X⟧) := by
    rw [← hX, ← PowerSeries.map_log (algebraMap ℚ ℂ)]
    exact PowerSeries.map_subst h1 (PowerSeries.log ℚ)
  rw [← h2]
  ext n
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_map, coeff_log_subst_neg_X_pow two_ne_zero,
    PowerSeries.coeff_mk, smul_eq_mul]
  by_cases hn : n = 0
  · subst hn
    simp
  · by_cases he : Even n
    · have hd : 2 ∣ n := even_iff_two_dvd.mp he
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      simp only [ne_eq, hn, not_false_eq_true, he, and_self, ↓reduceIte, hd]
      push_cast
      field_simp
      norm_num
    · have hd : ¬ 2 ∣ n := fun h ↦ he (even_iff_two_dvd.mpr h)
      simp [he, hd]

/-- Renaming the variable commutes with the logarithm: `log(1 - t_0²)` in the variable `t_0` of
`Fin 1` becomes `log(1 - z²)` in `ℂ⟦z⟧`. -/
theorem noGoB_iso_rename_log :
    MvPowerSeries.rename (fun _ : Fin 1 ↦ ())
        ((PowerSeries.log ℂ).subst (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2)) =
      (PowerSeries.log ℂ).subst (-(PowerSeries.X : ℂ⟦X⟧) ^ 2) := by
  rw [MvPowerSeries.rename_eq_subst,
    onsager_gl_subst_logSubst (MvPowerSeries.HasSubst.X_comp _) (by simp),
    ← MvPowerSeries.rename_eq_subst, map_neg, map_pow, MvPowerSeries.rename_X]
  rfl

/-- Renaming the variable in `f(t_0², t_0², t_0²)` (with `f = htFreeEnergy`) gives the reduced
free energy `F(z) = p(z²)`. -/
theorem noGoB_iso_rename_sq :
    MvPowerSeries.rename (fun _ : Fin 1 ↦ ())
        (MvPowerSeries.subst (fun _ : Fin 3 ↦ (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2)
          htFreeEnergy) = artMerF := by
  have hsq : MvPowerSeries.HasSubst
      (fun _ : Fin 3 ↦ (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp
  have hu : MvPowerSeries.HasSubst (fun _ : Unit ↦ (PowerSeries.X : ℂ⟦X⟧) ^ 2) :=
    (PowerSeries.HasSubst.X_pow two_ne_zero).const
  have hR : artMerF =
      MvPowerSeries.subst (fun _ : Fin 3 ↦ (PowerSeries.X : ℂ⟦X⟧) ^ 2) htFreeEnergy := by
    rw [artMerF, PowerSeries.map_expand, PowerSeries.expand_apply, isotropicSeries]
    exact (onsager_gl_subst_map hu _).trans (onsager_gl_subst_rename _ hu _)
  rw [hR, MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply hsq (MvPowerSeries.HasSubst.X_comp _)]
  congr 1
  funext s
  rw [← MvPowerSeries.rename_eq_subst, map_pow, MvPowerSeries.rename_X]
  rfl

/-- **The isotropic pressure series is `P`.** Renaming the single coupling variable of
`onsager_isoPressureSeries` gives `P(z) = log 2 - (3/2) log(1 - z²) + p(z²)`. -/
theorem noGoB_iso_rename :
    MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries = artMerP := by
  rw [onsager_isoPressureSeries, onsager_gl_subst_pressure (fun _ ↦ by simp), map_add, map_sub,
    MvPowerSeries.rename_C, map_smul, map_sum, noGoB_iso_rename_sq, artMerP,
    ← noGoB_iso_logTerm]
  simp only [noGoB_iso_rename_log, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, neg_smul, sub_eq_add_neg,
    show (1 / 2 : ℂ) * ((3 : ℕ) : ℂ) = 3 / 2 by norm_num]
  rfl

end

end Ising3D
