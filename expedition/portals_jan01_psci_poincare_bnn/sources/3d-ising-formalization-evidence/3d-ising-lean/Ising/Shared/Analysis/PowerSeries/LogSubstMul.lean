import Ising.Shared.Foundations.Prelude

/-!
# The formal logarithm is additive on products
-/

namespace Ising3D

open PowerSeries

/-- The exponential series over `ℚ` is exponential: `exp (X₀ + X₁) = exp X₀ * exp X₁`. -/
theorem isExponential_exp : IsExponential (exp ℚ) := by
  rw [isExponential_iff]
  refine ⟨fun p q ↦ ?_, constantCoeff_exp⟩
  have h : ((p + q).choose p : ℚ) * p.factorial * q.factorial = (p + q).factorial := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p q
  have hne : ((p + q).choose p : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right p q)).ne'
  simp only [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
  rw [← h]
  field_simp

/-- `exp (a + b) = exp a * exp b` for multivariate power series with zero constant term. -/
theorem exp_subst_add {σ : Type*} {a b : MvPowerSeries σ ℚ}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    (exp ℚ).subst (a + b) = (exp ℚ).subst a * (exp ℚ).subst b := by
  have hab : MvPowerSeries.HasSubst ![a, b] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (Fin.forall_fin_two.mpr ⟨ha, hb⟩)
  have h := congrArg (MvPowerSeries.subst ![a, b]) isExponential_exp.subst_add_eq_mul
  rw [MvPowerSeries.subst_mul hab] at h
  simp only [PowerSeries.subst] at h
  rw [MvPowerSeries.subst_comp_subst_apply (HasSubst.of_constantCoeff_zero (by simp)).const hab,
    MvPowerSeries.subst_comp_subst_apply (HasSubst.X 0).const hab,
    MvPowerSeries.subst_comp_subst_apply (HasSubst.X 1).const hab] at h
  simpa [PowerSeries.subst, MvPowerSeries.subst_add hab, MvPowerSeries.subst_X hab] using h

/-- `exp (log f) = f` for a multivariate power series `f` with constant coefficient `1`. -/
theorem exp_log_subst_eq_self {σ : Type*} {f : MvPowerSeries σ ℚ}
    (hf : MvPowerSeries.constantCoeff f = 1) :
    (exp ℚ).subst ((log ℚ).subst (f - 1)) = f := by
  have h1 : HasSubst (f - 1) := HasSubst.of_constantCoeff_zero (by simp [hf])
  rw [← subst_comp_subst_apply HasSubst.log h1, subst_exp_log, ← coe_substAlgHom h1, map_add,
    map_one, coe_substAlgHom, subst_X h1, add_sub_cancel]

/-- `log (exp c) = c` for a multivariate power series `c` with constant coefficient `0`. -/
theorem log_subst_exp_subst_sub_one {σ : Type*} {c : MvPowerSeries σ ℚ}
    (hc : MvPowerSeries.constantCoeff c = 0) :
    (log ℚ).subst ((exp ℚ).subst c - 1) = c := by
  have h1 : HasSubst c := HasSubst.of_constantCoeff_zero hc
  have h2 : (exp ℚ).subst c - 1 = (exp ℚ - 1).subst c := by
    rw [← coe_substAlgHom h1, map_sub, map_one]
  rw [h2, ← subst_comp_subst_apply HasSubst.exp_sub_one h1, subst_log_exp_sub_one, subst_X h1]

/-- `log (f g) = log f + log g` for multivariate power series with constant coefficient `1`. -/
theorem log_subst_mul {σ : Type*} (f g : MvPowerSeries σ ℚ)
    (hf : MvPowerSeries.constantCoeff f = 1) (hg : MvPowerSeries.constantCoeff g = 1) :
    (PowerSeries.log ℚ).subst (f * g - 1) =
      (PowerSeries.log ℚ).subst (f - 1) + (PowerSeries.log ℚ).subst (g - 1) := by
  have hf1 : MvPowerSeries.constantCoeff (f - 1) = 0 := by simp [hf]
  have hg1 : MvPowerSeries.constantCoeff (g - 1) = 0 := by simp [hg]
  have ha : MvPowerSeries.constantCoeff ((log ℚ).subst (f - 1)) = 0 :=
    constantCoeff_subst_eq_zero hf1 _ constantCoeff_log
  have hb : MvPowerSeries.constantCoeff ((log ℚ).subst (g - 1)) = 0 :=
    constantCoeff_subst_eq_zero hg1 _ constantCoeff_log
  conv_lhs =>
    rw [← exp_log_subst_eq_self hf, ← exp_log_subst_eq_self hg, ← exp_subst_add ha hb]
  exact log_subst_exp_subst_sub_one (by simp [ha, hb])

end Ising3D
