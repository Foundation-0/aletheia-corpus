import Ising.Shared.DifferentialEquations.Chudnovsky.Fundamental
import Ising.Shared.DifferentialEquations.Chudnovsky.KeyMain
import Ising.Shared.DifferentialEquations.Chudnovsky.Descent

/-!
# Chudnovsky's theorem over `ℚ`: the key lemma at an ordinary point

If `T(0) ≠ 0`, a vanishing determinant `det (Y^{0,U}_0 | … | Y^{0,U}_{n-1}) = 0` forces a nonzero
polynomial relation `λ · U = 0` whose degree is bounded independently of `U`. Assembled from the
formal fundamental matrix (`chud_exists_fundamental`), the analytic half (`chud_key_main`) and
the descent half (`chud_descent`).
-/

open Polynomial Matrix

namespace Ising3D

/-- **Key lemma at an ordinary point (A9.4).** Let `T ∈ ℚ[X]` with `T(0) ≠ 0` and
`B ∈ M_n(ℚ[X])`. There is `c0` such that for every `U ∈ ℚ[X]^n` with
`det (Y^{0,U}_0 | … | Y^{0,U}_{n-1}) = 0` there is `λ ∈ ℚ[X]^n`, `λ ≠ 0`, with
`natDegree λ_i ≤ c0` and `Σ_i λ_i U_i = 0`.
Proof: in `ℚ⟦X⟧`, `T` is a unit; let `W` be the fundamental matrix of `A := T⁻¹ B`
(`W' = -W A`, `W(0) = 1`), so that `T W' = -W B`. The constant `c0` is the one attached to `W`
by `chud_descent`; `chud_key_main` provides the rational relation `m` to which it applies. -/
theorem chud_key_lemma_ordinary {n : ℕ} (T : ℚ[X]) (hT0 : T.coeff 0 ≠ 0)
    (B : Matrix (Fin n) (Fin n) ℚ[X]) :
    ∃ c0 : ℕ, ∀ U : Fin n → ℚ[X], (chudYmat T B U).det = 0 →
      ∃ l : Fin n → ℚ[X], l ≠ 0 ∧ (∀ i, (l i).natDegree ≤ c0) ∧ ∑ i, l i * U i = 0 := by
  obtain ⟨W, hW, hW0⟩ := chud_exists_fundamental
    (Matrix.of fun i j : Fin n ↦ (T : PowerSeries ℚ)⁻¹ * (B i j : PowerSeries ℚ))
  obtain ⟨c0, hc0⟩ := chud_descent W hW0
  refine ⟨c0, fun U hU ↦ ?_⟩
  have hinv : (T : PowerSeries ℚ) * (T : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
      exact hT0)
  have hW' : ∀ a b, T • PowerSeries.derivative (W a b) = -∑ k, B k b • W a k := by
    intro a b
    rw [hW a b, Matrix.mul_apply, chud_smul_eq_coe_mul, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.of_apply, chud_smul_eq_coe_mul]
    calc (T : PowerSeries ℚ) * (W a k * ((T : PowerSeries ℚ)⁻¹ * (B k b : PowerSeries ℚ)))
        = ((T : PowerSeries ℚ) * (T : PowerSeries ℚ)⁻¹) * ((B k b : PowerSeries ℚ) * W a k) := by
          ring
      _ = (B k b : PowerSeries ℚ) * W a k := by rw [hinv, one_mul]
  obtain ⟨m, hm0, hm⟩ := chud_key_main T hT0 B W hW' U hU
  exact hc0 m U hm0 hm

end Ising3D
