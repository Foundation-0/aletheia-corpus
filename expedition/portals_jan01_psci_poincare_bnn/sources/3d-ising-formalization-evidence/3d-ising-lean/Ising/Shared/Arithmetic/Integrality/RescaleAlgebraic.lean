import Ising.Shared.Foundations.PressureSeries

/-!
# Rescaling the variable preserves algebraicity and commutes with the exponential
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- Rescaling the variable by a nonzero constant preserves algebraicity over `ℂ[t]`. -/
theorem isAlgebraic_rescale (a : ℂ) (ha : a ≠ 0) (P : ℂ⟦X⟧) (h : IsAlgebraic ℂ[X] P) :
    IsAlgebraic ℂ[X] (PowerSeries.rescale a P) := by
  obtain ⟨G, hG0, hG⟩ := h
  have hcoe : ∀ p : ℂ[X], algebraMap ℂ[X] ℂ⟦X⟧ p = (p : ℂ⟦X⟧) := fun p ↦ by
    rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
    rfl
  let φ : ℂ[X] →+* ℂ[X] := Polynomial.compRingHom (Polynomial.C a * Polynomial.X)
  have hφ : ∀ (p : ℂ[X]) (n : ℕ), (φ p).coeff n = p.coeff n * a ^ n := fun p n ↦
    Polynomial.comp_C_mul_X_coeff
  have hφinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun p hp ↦ ?_
    ext n
    have := hφ p n
    rw [hp, Polynomial.coeff_zero, eq_comm, mul_eq_zero] at this
    simpa [ha] using this
  have key : (PowerSeries.rescale a).comp (algebraMap ℂ[X] ℂ⟦X⟧) =
      (algebraMap ℂ[X] ℂ⟦X⟧).comp φ := by
    refine RingHom.ext fun p ↦ PowerSeries.ext fun n ↦ ?_
    simp only [RingHom.comp_apply, hcoe, PowerSeries.coeff_rescale, Polynomial.coeff_coe, hφ,
      mul_comm]
  refine ⟨G.map φ, (Polynomial.map_ne_zero_iff hφinj).2 hG0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← key, ← Polynomial.hom_eval₂,
    ← Polynomial.aeval_def, hG, map_zero]

/-- Rescaling commutes with the formal exponential. -/
theorem exp_subst_rescale (a : ℂ) (P : ℂ⟦X⟧) (hP0 : PowerSeries.constantCoeff P = 0) :
    (PowerSeries.exp ℂ).subst (PowerSeries.rescale a P) =
      PowerSeries.rescale a ((PowerSeries.exp ℂ).subst P) := by
  have h1 : PowerSeries.HasSubst P := PowerSeries.HasSubst.of_constantCoeff_zero' hP0
  rw [PowerSeries.rescale_eq_subst, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply h1 (PowerSeries.HasSubst.smul_X' a)]

end Ising3D
