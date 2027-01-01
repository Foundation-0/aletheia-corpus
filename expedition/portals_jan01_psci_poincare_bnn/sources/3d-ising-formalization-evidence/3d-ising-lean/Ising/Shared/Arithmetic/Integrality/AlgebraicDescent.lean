import Ising.Shared.Foundations.PressureSeries
import Ising.Shared.Arithmetic.Integrality.FunctionalDescent

/-!
# Algebraicity over `ℂ[t]` of a rational power series descends to `ℚ[t]`
-/

open scoped Polynomial

namespace Ising3D

/-- If a power series with rational coefficients is algebraic over `ℂ[t]`, it is algebraic over
`ℚ[t]`. -/
theorem isAlgebraic_rat_of_isAlgebraic_complex (P : PowerSeries ℚ)
    (h : IsAlgebraic ℂ[X] (PowerSeries.map (algebraMap ℚ ℂ) P)) : IsAlgebraic ℚ[X] P := by
  obtain ⟨F, hF0, hF⟩ := h
  obtain ⟨j₀, hj₀⟩ : ∃ j, F.coeff j ≠ 0 :=
    ⟨F.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hF0⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ →ₗ[ℚ] ℚ, polyFunctional lam (F.coeff j₀) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hj₀ (eq_zero_of_forall_polyFunctional _ hc)
  set G : ℚ[X][X] :=
    ∑ j ∈ F.support, Polynomial.monomial j (polyFunctional lam (F.coeff j)) with hGdef
  have hG : ∀ j, G.coeff j = polyFunctional lam (F.coeff j) := by
    intro j
    rw [hGdef, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with hj
    · rfl
    · rw [Polynomial.notMem_support_iff.mp hj, polyFunctional_zero]
  refine ⟨G, fun hG0 ↦ hlam ?_, ?_⟩
  · rw [← hG, hG0, Polynomial.coeff_zero]
  rw [Polynomial.aeval_eq_sum_range' (n := F.natDegree + G.natDegree + 1) (by omega)] at hF ⊢
  ext n
  rw [map_sum, map_zero]
  simp_rw [hG, ← lam_coeff_smul_map, map_pow]
  rw [← map_sum, ← map_sum, hF, map_zero, map_zero]

end Ising3D
