import Ising.Shared.Analysis.PowerSeries.LogSubstMul

/-!
# `exp ∘ log = id` for multivariate power series, and degreewise dependence of `exp`
-/

namespace Ising3D

/-- `exp (log f) = f` for a multivariate power series with constant coefficient `1`. -/
theorem exp_subst_log_subst {σ : Type*} (f : MvPowerSeries σ ℚ)
    (hf : MvPowerSeries.constantCoeff f = 1) :
    (PowerSeries.exp ℚ).subst ((PowerSeries.log ℚ).subst (f - 1)) = f :=
  exp_log_subst_eq_self hf

/-- The coefficients of `exp a` in total degree `≤ n` depend only on the coefficients of `a` in
total degree `≤ n`. -/
theorem coeff_exp_subst_congr {σ : Type*} (a b : MvPowerSeries σ ℚ)
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) (n : ℕ)
    (h : ∀ m : σ →₀ ℕ, m.degree ≤ n → MvPowerSeries.coeff m a = MvPowerSeries.coeff m b)
    (m : σ →₀ ℕ) (hm : m.degree ≤ n) :
    MvPowerSeries.coeff m ((PowerSeries.exp ℚ).subst a) =
      MvPowerSeries.coeff m ((PowerSeries.exp ℚ).subst b) := by
  classical
  have hpow : ∀ k : ℕ, ∀ m : σ →₀ ℕ, m.degree ≤ n →
      MvPowerSeries.coeff m (a ^ k) = MvPowerSeries.coeff m (b ^ k) := by
    intro k
    induction k with
    | zero => intro m _; rfl
    | succ k ih =>
      intro m hm
      rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h1 : p.1.degree ≤ n := by
        have := congrArg Finsupp.degree hp
        rw [map_add] at this
        omega
      have h2 : p.2.degree ≤ n := by
        have := congrArg Finsupp.degree hp
        rw [map_add] at this
        omega
      rw [ih p.1 h1, h p.2 h2]
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero ha),
    PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hb)]
  exact finsum_congr fun k ↦ by rw [hpow k m hm]

end Ising3D
