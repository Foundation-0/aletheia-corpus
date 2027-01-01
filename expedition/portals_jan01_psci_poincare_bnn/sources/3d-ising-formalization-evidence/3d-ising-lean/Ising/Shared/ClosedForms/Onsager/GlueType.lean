import Ising.Shared.ClosedForms.Onsager.Glue
import Ising.Shared.ClosedForms.Onsager.Closure

/-!
# Glue for the Onsager-type routes: removing the elementary part

If the pressure series, after a monomial substitution `t_j ↦ c_j t_{σ j}`, is of Onsager type,
then so is the reduced part `f((c_0 t_{σ 0})², (c_1 t_{σ 1})², (c_2 t_{σ 2})²)`: by
`onsager_gl_subst_pressure` the substituted series is
`ln 2 - ½ Σ_d ln(1 - c_d² t_{σ d}²) + f(…)`, and the elementary part is removed by adding the
logarithms `½ ln(1 - c_d² t_{σ d}²)` (`onsager_type_add_log`) and the constant `-ln 2`
(`onsager_type_add_C`).
-/

namespace Ising3D

open MvPowerSeries

/-- **Removing the elementary part.** If `a_d` is the image of a polynomial `p_d` without
constant term and `ln 2 - ½ Σ_d ln(1 - a_d²) + R` is of Onsager type, then so is `R`. -/
theorem onsager_gl_type_of_elem {n : ℕ} {a : Fin 3 → MvPowerSeries (Fin n) ℂ}
    (p : Fin 3 → MvPolynomial (Fin n) ℂ) (hp : ∀ d, MvPolynomial.constantCoeff (p d) = 0)
    (hpa : ∀ d, (p d : MvPowerSeries (Fin n) ℂ) = a d) {R : MvPowerSeries (Fin n) ℂ}
    (h : OnsagerType (C (Real.log 2 : ℂ) -
      (1 / 2 : ℂ) • ∑ d : Fin 3, (PowerSeries.log ℂ).subst (-(a d) ^ 2) + R)) :
    OnsagerType R := by
  have hQ : ∀ d, MvPolynomial.constantCoeff (1 - p d ^ 2) = 1 := fun d ↦ by simp [hp d]
  have hcoe : ∀ d, ((1 - p d ^ 2 : MvPolynomial (Fin n) ℂ) : MvPowerSeries (Fin n) ℂ) - 1 =
      -(a d) ^ 2 := fun d ↦ by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one, map_pow,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, hpa]
    ring
  have h4 := onsager_type_add_C (onsager_type_add_log (onsager_type_add_log
    (onsager_type_add_log h _ (hQ 0) (1 / 2)) _ (hQ 1) (1 / 2)) _ (hQ 2) (1 / 2))
    (-(Real.log 2 : ℂ))
  rw [hcoe, hcoe, hcoe] at h4
  convert h4 using 1
  rw [Fin.sum_univ_three, map_neg]
  module

/-- **Reduction to the squared free energy.** If the pressure series after the monomial
substitution `t_j ↦ c_j t_{σ j}` is of Onsager type, then so is
`f((c_0 t_{σ 0})², (c_1 t_{σ 1})², (c_2 t_{σ 2})²)`. -/
theorem onsager_gl_type_reduce {n : ℕ} (σ : Fin 3 → Fin n) (c : Fin 3 → ℂ)
    (h : OnsagerType (subst (fun j ↦ c j • (X (σ j) : MvPowerSeries (Fin n) ℂ))
      onsager_pressureSeries)) :
    OnsagerType (subst (fun i ↦ (c i • (X (σ i) : MvPowerSeries (Fin n) ℂ)) ^ 2)
      htFreeEnergy) := by
  rw [onsager_gl_subst_pressure fun j ↦ by simp] at h
  refine onsager_gl_type_of_elem (fun j ↦ MvPolynomial.C (c j) * MvPolynomial.X (σ j))
    (fun j ↦ by simp) (fun j ↦ ?_) h
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_X, smul_eq_C_mul]

end Ising3D
