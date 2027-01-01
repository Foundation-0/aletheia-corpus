import Ising.Shared.MagneticField.General.GasLimit
import Ising.Shared.MagneticField.Isotropic.Coefficients

/-!
# The general model in a field: the isotropic diagonal

Let `σ = (0, 1, 1, 1) : Fin 4 → Fin 2`; renaming the variables by `σ` sets `q_0 = q_1 = q_2 = w`.
Since every directional boundary count `|∂_d S|` is even,
`|∂_0 S|/2 + |∂_1 S|/2 + |∂_2 S|/2 = |∂S|/2`, so the renaming sends the polynomial `Ξ_L` of the
general model to that of the isotropic model in a field. Renaming is the substitution
`X_j ↦ X_{σ j}` (`MvPowerSeries.rename_eq_subst`), which commutes with the formal logarithm, so it
sends `log Ξ_L` to `log Ξ_L^{iso}`. The coefficient of `x` in a renamed series is the finite sum
of the coefficients over the preimage of `x` (`MvPowerSeries.coeff_rename`), so renaming commutes
with the coefficientwise limit `L → ∞`.
-/

open Filter Topology

namespace Ising3D

/-- Renaming `q_0, q_1, q_2 ↦ w` sends the weight `μ^{|S|} Π_d q_d^{|∂_d S|/2}` to
`μ^{|S|} w^{|∂S|/2}`. -/
theorem genFldM_rename_monomial (S : Finset Site) :
    MvPolynomial.rename (![0, 1, 1, 1] : Fin 4 → Fin 2)
        (MvPolynomial.monomial (genFld_expo S) (1 : ℤ)) =
      MvPolynomial.X 0 ^ S.card * MvPolynomial.X 1 ^ isoFld_half S := by
  have hhalf : isoFld_half S =
      (lowT_bdry 0 S).card / 2 + (lowT_bdry 1 S).card / 2 + (lowT_bdry 2 S).card / 2 := by
    unfold isoFld_half
    rw [genFldM_half_add ((lowT_bdry_card_even 0 S).add (lowT_bdry_card_even 1 S))
        (lowT_bdry_card_even 2 S),
      genFldM_half_add (lowT_bdry_card_even 0 S) (lowT_bdry_card_even 1 S)]
  rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, hhalf,
    genFld_expo]
  congr 2
  simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.single_add]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  abel

/-- Renaming `q_0, q_1, q_2 ↦ w` sends `Ξ_L` to the polynomial of the isotropic model. -/
theorem genFldM_rename_Xi (L : ℕ) :
    MvPolynomial.rename (![0, 1, 1, 1] : Fin 4 → Fin 2) (genFld_Xi L) = isoFld_Xi L := by
  rw [genFld_Xi, map_sum, isoFld_Xi]
  exact Finset.sum_congr rfl fun S _ ↦ genFldM_rename_monomial S

/-- Renaming `q_0, q_1, q_2 ↦ w` sends `log Ξ_L` to `log Ξ_L` of the isotropic model. -/
theorem genFldM_rename_logXi (L : ℕ) :
    MvPowerSeries.rename (![0, 1, 1, 1] : Fin 4 → Fin 2) (genFld_logXi L) = isoFld_logXi L := by
  have hP1 : PowerSeries.HasSubst (genFldM_ser (lowT_cube L) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (genFldM_constantCoeff_ser_sub_one _)
  have hb : MvPowerSeries.HasSubst
      (MvPowerSeries.X ∘ (![0, 1, 1, 1] : Fin 4 → Fin 2) : Fin 4 → MvPowerSeries (Fin 2) ℚ) :=
    MvPowerSeries.HasSubst.X_comp _
  rw [genFldM_logXi_eq, genFldM_log, MvPowerSeries.rename_eq_subst, isoFld_logXi,
    PowerSeries.subst_def, PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply hP1.const hb]
  congr 1
  funext _
  rw [← MvPowerSeries.rename_eq_subst, map_sub, map_one, genFldM_ser, MvPowerSeries.rename_coe,
    ← MvPolynomial.map_rename, show genFldM_poly (lowT_cube L) = genFld_Xi L from rfl,
    genFldM_rename_Xi]

/-- Renaming `q_0, q_1, q_2 ↦ w` sends the reduced pressure of the general model to that of the
isotropic model in a field. -/
theorem genFldM_rename_freeEnergy :
    MvPowerSeries.rename (![0, 1, 1, 1] : Fin 4 → Fin 2) genFld_freeEnergy =
      isoFld_freeEnergy := by
  ext x
  rw [MvPowerSeries.coeff_rename]
  set F := (Filter.TendstoCofinite.finite_preimage_singleton
    (Finsupp.mapDomain (![0, 1, 1, 1] : Fin 4 → Fin 2)) x).toFinset
  have hsum : ∀ L : ℕ, MvPowerSeries.coeff x (isoFld_logXi L) =
      F.sum fun d ↦ MvPowerSeries.coeff d (genFld_logXi L) := fun L ↦ by
    rw [← genFldM_rename_logXi, MvPowerSeries.coeff_rename]
  have hlim : Tendsto (fun L : ℕ ↦
      ((MvPowerSeries.coeff x (isoFld_logXi L) / (L : ℚ) ^ 3 : ℚ) : ℝ)) atTop
      (𝓝 ((F.sum fun d ↦ MvPowerSeries.coeff d genFld_freeEnergy : ℚ) : ℝ)) := by
    have h := tendsto_finsetSum F fun d _ ↦ genFldM_tendsto_real d
    simp only [← genFldM_coeff_freeEnergy] at h
    push_cast at h ⊢
    refine h.congr fun L ↦ ?_
    rw [hsum]
    push_cast
    rw [Finset.sum_div]
  exact (Rat.cast_injective (tendsto_nhds_unique hlim (isoFld_coeff_tendsto x))).trans rfl

end Ising3D
