import Ising.Shared.Isotropic.Coupling.NotAlgebraic
import Ising.Shared.Arithmetic.Integrality.EulerIntegral

/-!
# Statements C8–C12 of `Challenge_full.lean`: Euler integrality and non-algebraicity
-/

noncomputable section

open scoped PowerSeries Polynomial

namespace Ising3D

/-- The formal exponential `exp g` of a power series `g` with zero constant term. -/
def formalExp {σ : Type*} (g : MvPowerSeries σ ℚ) : MvPowerSeries σ ℚ :=
  (PowerSeries.exp ℚ).subst g

/-- `g ∈ ℤ[[X]]`: every coefficient of `g` is an integer. -/
def HasIntegerCoeffs {σ : Type*} (g : MvPowerSeries σ ℚ) : Prop :=
  ∃ G : MvPowerSeries σ ℤ, MvPowerSeries.map (Int.castRingHom ℚ) G = g

/-- **C8** (Theorem E, Euler integrality): `exp f ∈ 1 + (q, u, v) ℤ[[q, u, v]]`. -/
theorem formalExp_htFreeEnergy_integral :
    ∃ G : MvPowerSeries (Fin 3) ℤ, MvPowerSeries.constantCoeff G = 1 ∧
      MvPowerSeries.map (Int.castRingHom ℚ) G = formalExp htFreeEnergy := by
  obtain ⟨F, hF1, hF⟩ := exp_htFreeEnergy_integral
  exact ⟨F, hF1, hF.symm⟩

/-- **C9** (Theorem E, "hence"): `exp p ∈ 1 + t ℤ[[t]]`. -/
theorem formalExp_isotropicSeries_integral :
    ∃ G : ℤ⟦X⟧, PowerSeries.constantCoeff G = 1 ∧
      PowerSeries.map (Int.castRingHom ℚ) G = formalExp isotropicSeries := by
  obtain ⟨E, hE1, hE⟩ := exp_isotropicSeries_integral
  exact ⟨E, hE1, hE.symm⟩

/-- **C10** (Theorem D1′, Lemma): if `0 ≠ g ∈ t ℚ[[t]]` and `exp g ∈ 1 + t ℤ[[t]]`, then `g` is
not algebraic over `ℂ(t)` (stated over `ℂ[t]`, which is the same thing). -/
theorem not_isAlgebraic_of_formalExp_integral (g : ℚ⟦X⟧)
    (hg₀ : PowerSeries.constantCoeff g = 0) (hg : g ≠ 0)
    (hexp : HasIntegerCoeffs (formalExp g)) :
    ¬ IsAlgebraic ℂ[X] (PowerSeries.map (algebraMap ℚ ℂ) g) := by
  intro halg
  obtain ⟨G, hG⟩ := hexp
  have hG1 : PowerSeries.constantCoeff G = 1 := by
    have h := congrArg MvPowerSeries.constantCoeff hG
    rw [formalExp, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hg₀,
      PowerSeries.constantCoeff_exp, map_one, MvPowerSeries.constantCoeff_map,
      Int.coe_castRingHom, Int.cast_eq_one] at h
    exact h
  exact hg (eq_zero_of_isAlgebraic_of_exp_integral g hg₀ G hG1 hG.symm halg)

/-- **C11** (Theorem D1′): the isotropic reduced pressure `p(t)` is not algebraic over `ℂ(t)`. -/
theorem isotropicSeries_not_algebraic :
    ¬ IsAlgebraic ℂ[X] (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) :=
  isotropicSeries_not_isAlgebraic

/-- **C12** (Theorem D1′, second application): `2(ψ - ln 2) = 2 p(t) - 3 log(1 - t)` is not
algebraic over `ℂ(t)`. -/
theorem twice_pressure_series_not_algebraic :
    ¬ IsAlgebraic ℂ[X] (PowerSeries.map (algebraMap ℚ ℂ)
      (2 • isotropicSeries - 3 • (PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧)))) := by
  set p := isotropicSeries with hp
  set L := (PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧)) with hL
  have hp0 : MvPowerSeries.constantCoeff p = 0 := constantCoeff_isotropicSeries
  have hX : MvPowerSeries.constantCoeff (-(PowerSeries.X : ℚ⟦X⟧)) = 0 := by
    rw [map_neg, neg_eq_zero]
    exact PowerSeries.constantCoeff_X
  have hL0 : MvPowerSeries.constantCoeff L = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero hX _ PowerSeries.constantCoeff_log
  have hnL0 : MvPowerSeries.constantCoeff (-L) = 0 := by simp [hL0]
  have hinv : (1 - PowerSeries.X : ℚ⟦X⟧) * PowerSeries.mk 1 = 1 := by
    rw [mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one]
  have h1X : MvPowerSeries.constantCoeff (1 - PowerSeries.X : ℚ⟦X⟧) = 1 := by
    rw [map_sub, map_one, sub_eq_self]
    exact PowerSeries.constantCoeff_X
  have hM1 : MvPowerSeries.constantCoeff (PowerSeries.mk 1 : ℚ⟦X⟧) = 1 :=
    PowerSeries.coeff_mk 0 1
  have hnegL : -L = (PowerSeries.log ℚ).subst (PowerSeries.mk 1 - 1 : ℚ⟦X⟧) := by
    rw [log_subst_of_mul_eq_one (1 - PowerSeries.X) (PowerSeries.mk 1) h1X hinv,
      sub_sub_cancel_left]
  have hexpL : (PowerSeries.exp ℚ).subst (-L) = PowerSeries.mk 1 := by
    rw [hnegL]
    exact exp_log_subst_eq_self hM1
  obtain ⟨E, hE1, hE⟩ := exp_isotropicSeries_integral
  have hg : 2 • p - 3 • L = p + p + (-L + -L + -L) := by
    abel
  have hg0 : MvPowerSeries.constantCoeff (2 • p - 3 • L) = 0 := by
    rw [hg]
    simp [hp0, hL0]
  have hM : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk 1) = PowerSeries.mk 1 := by
    ext n
    simp
  have hexp : (PowerSeries.exp ℚ).subst (2 • p - 3 • L) = PowerSeries.map (Int.castRingHom ℚ)
      (E * E * (PowerSeries.mk 1 * PowerSeries.mk 1 * PowerSeries.mk 1)) := by
    rw [hg, exp_subst_add (by simp [hp0]) (by simp [hnL0]), exp_subst_add hp0 hp0,
      exp_subst_add (by simp [hnL0]) hnL0, exp_subst_add hnL0 hnL0, hexpL, hE]
    simp [hM]
  have hE1' : PowerSeries.constantCoeff
      (E * E * (PowerSeries.mk 1 * PowerSeries.mk 1 * PowerSeries.mk (1 : ℕ → ℤ))) = 1 := by
    simp [hE1]
  intro halg
  have hzero := eq_zero_of_isAlgebraic_of_exp_integral _ hg0 _ hE1' hexp halg
  have hL1 : PowerSeries.coeff 1 L = -1 := by
    rw [hL, ← neg_one_smul ℚ PowerSeries.X, ← PowerSeries.rescale_eq_subst,
      PowerSeries.coeff_rescale]
    simp
  have h1 := congrArg (PowerSeries.coeff 1) hzero
  simp [hp, coeff_one_isotropicSeries, hL1] at h1

end Ising3D
