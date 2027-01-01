import Ising.Shared.Foundations.PressureSeries

/-!
# Descent of differential relations from `ℂ` to `ℚ` by `ℚ`-linear functionals

If a differential operator with coefficients in `ℂ[t]` annihilates a power series with rational
coefficients, then applying any `ℚ`-linear functional `ℂ → ℚ` to all the coefficients of the
operator gives an operator over `ℚ[t]` that still annihilates the series.
-/

open scoped Polynomial

namespace Ising3D

/-- Apply a `ℚ`-linear functional `ℂ → ℚ` to every coefficient of a complex polynomial. -/
noncomputable def polyFunctional (lam : ℂ →ₗ[ℚ] ℚ) (c : ℂ[X]) : ℚ[X] :=
  ∑ k ∈ c.support, Polynomial.monomial k (lam (c.coeff k))

/-- The coefficients of `polyFunctional lam c` are the images of the coefficients of `c`. -/
theorem coeff_polyFunctional (lam : ℂ →ₗ[ℚ] ℚ) (c : ℂ[X]) (k : ℕ) :
    (polyFunctional lam c).coeff k = lam (c.coeff k) := by
  rw [polyFunctional, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hk, map_zero]

/-- A complex polynomial killed by every `ℚ`-linear functional (coefficientwise) is zero. -/
theorem eq_zero_of_forall_polyFunctional (c : ℂ[X])
    (h : ∀ lam : ℂ →ₗ[ℚ] ℚ, polyFunctional lam c = 0) : c = 0 := by
  ext k
  rw [Polynomial.coeff_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℚ (c.coeff k)).mp fun lam ↦ ?_
  rw [← coeff_polyFunctional, h lam, Polynomial.coeff_zero]

/-- `polyFunctional lam` sends the zero polynomial to zero. -/
@[simp]
theorem polyFunctional_zero (lam : ℂ →ₗ[ℚ] ℚ) : polyFunctional lam 0 = 0 := by
  simp [polyFunctional]

/-- Formal differentiation commutes with extending the coefficients from `ℚ` to `ℂ`. -/
theorem iterDeriv_map (i : ℕ) (P : PowerSeries ℚ) :
    iterDeriv i (PowerSeries.map (algebraMap ℚ ℂ) P) =
      PowerSeries.map (algebraMap ℚ ℂ)
        ((fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterDeriv, Function.iterate_succ_apply', ← iterDeriv, ih, Function.iterate_succ_apply']
    ext n
    simp [PowerSeries.coeff_derivative]

/-- Applying `lam` to a coefficient of `c • S` (with `S` rational) gives the corresponding
coefficient of `polyFunctional lam c • S`. -/
theorem lam_coeff_smul_map (lam : ℂ →ₗ[ℚ] ℚ) (c : ℂ[X]) (S : PowerSeries ℚ) (n : ℕ) :
    lam (PowerSeries.coeff n (c • PowerSeries.map (algebraMap ℚ ℂ) S)) =
      PowerSeries.coeff n (polyFunctional lam c • S) := by
  rw [Algebra.smul_def, Algebra.smul_def, PowerSeries.algebraMap_apply',
    PowerSeries.algebraMap_apply', PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [PowerSeries.coeff_map, Polynomial.coeff_coe, coeff_polyFunctional,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- If `Σ_i a_i(t) P^{(i)}(t) = 0` with `a_i ∈ ℂ[t]` and `P ∈ ℚ⟦t⟧`, then for every `ℚ`-linear
functional `lam : ℂ → ℚ` the operator with coefficients `polyFunctional lam (a i) ∈ ℚ[t]` also
annihilates `P`. -/
theorem functional_descent (lam : ℂ →ₗ[ℚ] ℚ) (P : PowerSeries ℚ) (a : ℕ →₀ ℂ[X])
    (ha : (a.sum fun i c ↦ c • iterDeriv i (PowerSeries.map (algebraMap ℚ ℂ) P)) = 0) :
    ∃ q : ℕ →₀ ℚ[X], (∀ i, q i = polyFunctional lam (a i)) ∧
      (q.sum fun i c ↦ c • (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P) = 0 := by
  refine ⟨a.mapRange (polyFunctional lam) (polyFunctional_zero lam), fun i ↦ rfl, ?_⟩
  rw [Finsupp.sum_mapRange_index fun i ↦ by simp]
  ext n
  rw [Finsupp.sum] at ha
  rw [Finsupp.sum, map_sum, map_zero]
  simp only [← lam_coeff_smul_map, ← iterDeriv_map]
  rw [← map_sum, ← map_sum, ha, map_zero, map_zero]

end Ising3D
