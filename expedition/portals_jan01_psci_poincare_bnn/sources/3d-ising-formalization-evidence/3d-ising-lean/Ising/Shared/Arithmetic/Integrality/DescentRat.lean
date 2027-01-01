import Ising.Shared.Foundations.PressureSeries
import Ising.Shared.Arithmetic.Integrality.FunctionalDescent

/-!
# D-finiteness over `ℂ(t)` of a rational power series descends to `ℚ(t)` (ALG-0)
-/

open scoped Polynomial

namespace Ising3D

/-- **ALG-0.** If a power series with rational coefficients is annihilated by a nonzero
differential operator with coefficients in `ℂ[t]`, then it is annihilated by a nonzero operator
with coefficients in `ℚ[t]`. -/
theorem exists_rat_annihilator (P : PowerSeries ℚ)
    (h : IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) P)) :
    ∃ q : ℕ →₀ ℚ[X], q ≠ 0 ∧
      (q.sum fun i c ↦ c • (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P) = 0 := by
  obtain ⟨a, ha0, ha⟩ := h
  obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp ha0
  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ →ₗ[ℚ] ℚ, polyFunctional lam (a i₀) ≠ 0 :=
    not_forall.mp fun hall ↦ hi₀ (eq_zero_of_forall_polyFunctional (a i₀) hall)
  obtain ⟨q, hq, hqP⟩ := functional_descent lam P a ha
  exact ⟨q, fun hq0 ↦ hlam (by rw [← hq, hq0, Finsupp.coe_zero, Pi.zero_apply]), hqP⟩

end Ising3D
