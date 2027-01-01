import Ising.PaperII.Moments.Heights.Height
import Ising.PaperII.Moments.Transforms.Binom
import Ising.Shared.Pressure.LeeYang.LeeYangMeasure

/-!
# Stage ExAE: the moments of the Lee–Yang measure are the moment polynomials

Bulk form of (ons:power-sums), (ons:fold), (ons:moment-power), (ons:moment-poly) and of the first
relation of (field:moments) of `cubic_ising_onsager.tex` (tex 534-561, 716-719; inventory entries
J33, J35, J53 (e)). The paper states these identities for the empirical measures of the zeros on
large tori (stage ExAH); here they are proved for the thermodynamic Lee–Yang measure `μ_K` of the
library, that is for every measure with the property of `exists_leeYang_measure`: an
inversion-invariant probability measure on the unit circle with
`∫ Re z^n dμ = -n b_n(K)` for `n ≥ 1`.

* `exAE_q_moment`: `∫ Re z^m dμ = q_m(y)`, `y = e^{-4K}`, `m ≥ 1`;
* `exAE_moment_power`: `4^n ∫ λ^n dμ = binom(2n, n) + 2 Σ_{m=1}^{n} binom(2n, n+m) q_m(y)`, where
  `λ = cos²(θ/2) = (1 + Re z)/2` is the fold (ons:fold);
* `exAE_moment_identity`: for `n ≥ 1`, `∫ λ^n dμ = 2 C_n(y)/4^n = M_n(K) = 2 d^n B_n(y)`;
* `exAE_moment_M`: `∫ λ^n dμ = M_n(K)` for every `n ≥ 0` (`M_0 = 1`);
* `exAE_moment_exists`: for `K ≥ 0` such a measure exists.
-/

open MeasureTheory Polynomial

set_option autoImplicit false

namespace Ising3D

/-- The functions `z ↦ Re z^m` are integrable against every finite measure on the circle. -/
theorem exAE_integrable_re_pow (μ : Measure Circle) [IsFiniteMeasure μ] (m : ℕ) :
    Integrable (fun z : Circle ↦ ((z : ℂ) ^ m).re) μ :=
  Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun z ↦ by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (by simp))

/-- **The power sums are the cosine moments** (bulk form of (ons:power-sums)). For every measure
`μ` on the circle with the property of `exists_leeYang_measure` and every `m ≥ 1`,
`∫ Re z^m dμ = q_m(y)`, `y = e^{-4K}`. -/
theorem exAE_q_moment (K : ℝ) (μ : Measure Circle)
    (hμ : IsProbabilityMeasure μ ∧ μ.map (fun z ↦ z⁻¹) = μ ∧
      ∀ n : ℕ, 1 ≤ n → ∫ z : Circle, ((z : ℂ) ^ n).re ∂μ = -(n : ℝ) * mayerCoeff n K)
    (m : ℕ) (hm : 1 ≤ m) :
    ∫ z : Circle, ((z : ℂ) ^ m).re ∂μ = aeval (exAE_y K) (exAE_q m) := by
  rw [exAE_q_eval_y]
  exact hμ.2.2 m hm

/-- **Bulk form of (ons:moment-power).** With the fold `λ = cos²(θ/2) = (1 + Re z)/2`,
`4^n ∫ λ^n dμ = binom(2n, n) + 2 Σ_{m=1}^{n} binom(2n, n+m) q_m(y)` for every `n`. -/
theorem exAE_moment_power (K : ℝ) (μ : Measure Circle)
    (hμ : IsProbabilityMeasure μ ∧ μ.map (fun z ↦ z⁻¹) = μ ∧
      ∀ n : ℕ, 1 ≤ n → ∫ z : Circle, ((z : ℂ) ^ n).re ∂μ = -(n : ℝ) * mayerCoeff n K)
    (n : ℕ) :
    (4 : ℝ) ^ n * ∫ z : Circle, ((1 + (z : ℂ).re) / 2) ^ n ∂μ =
      (Nat.centralBinom n : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose (2 * n) (n + m) : ℝ) * aeval (exAE_y K) (exAE_q m) := by
  have hprob := hμ.1
  have hsum : Integrable (fun z : Circle ↦ ∑ m ∈ Finset.Icc 1 n,
      (Nat.choose (2 * n) (n + m) : ℝ) * ((z : ℂ) ^ m).re) μ :=
    integrable_finsetSum _ fun m _ ↦ (exAE_integrable_re_pow μ m).const_mul _
  simp only [exAA_circle_identity]
  rw [integral_const_mul, integral_add (integrable_const _) (hsum.const_mul 2),
    integral_const_mul, integral_finsetSum _ fun m _ ↦
      (exAE_integrable_re_pow μ m).const_mul _]
  simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [← mul_assoc, ← mul_pow, show (4 : ℝ) * 4⁻¹ = 1 by norm_num, one_pow, one_mul]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun m hm ↦ ?_))
  rw [exAE_q_moment K μ hμ m (Finset.mem_Icc.1 hm).1]

/-- **The moments of the Lee–Yang measure** (bulk form of (ons:moment-power), (ons:moment-poly)
and of `M_n = 2 d^n B_n` in (field:moments)). For `n ≥ 1`,
`∫ λ^n dμ = 2 C_n(y) / 4^n = M_n(K)`, with `λ = (1 + Re z)/2` and `y = e^{-4K}`. -/
theorem exAE_moment_identity (K : ℝ) (μ : Measure Circle)
    (hμ : IsProbabilityMeasure μ ∧ μ.map (fun z ↦ z⁻¹) = μ ∧
      ∀ n : ℕ, 1 ≤ n → ∫ z : Circle, ((z : ℂ) ^ n).re ∂μ = -(n : ℝ) * mayerCoeff n K)
    (n : ℕ) (hn : 1 ≤ n) :
    ∫ z : Circle, ((1 + (z : ℂ).re) / 2) ^ n ∂μ = 2 * aeval (exAE_y K) (exAE_C n) / 4 ^ n ∧
      ∫ z : Circle, ((1 + (z : ℂ).re) / 2) ^ n ∂μ = exAE_M n K := by
  have hp := exAE_moment_power K μ hμ n
  have h2 : (2 : ℝ) * aeval (exAE_y K) (exAE_C n) = (Nat.centralBinom n : ℝ) +
      2 * ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose (2 * n) (n + m) : ℝ) * aeval (exAE_y K) (exAE_q m) := by
    have hc : ∀ k : ℕ, aeval (exAE_y K) (Polynomial.C ((k : ℕ) : ℤ)) = (k : ℝ) := fun k ↦ by
      rw [aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_natCast]
    have h := congrArg (aeval (exAE_y K)) (exAE_two_mul_C n hn)
    rw [map_mul, map_add, map_mul, map_sum, hc] at h
    rw [show (aeval (exAE_y K)) (2 : ℤ[X]) = (2 : ℝ) from map_ofNat _ 2] at h
    rw [h]
    exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun m _ ↦ by rw [map_mul, hc]))
  have h4 : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1 : ∫ z : Circle, ((1 + (z : ℂ).re) / 2) ^ n ∂μ =
      2 * aeval (exAE_y K) (exAE_C n) / 4 ^ n := by
    rw [eq_div_iff h4, h2, ← hp]
    ring
  refine ⟨h1, ?_⟩
  have hn0 : n ≠ 0 := by omega
  rw [h1, exAE_M]
  simp only [hn0, ↓reduceIte]
  rw [exAE_C_eval n hn, exAE_d, div_pow]
  field_simp

/-- `∫ λ^n dμ = M_n(K)` for every `n ≥ 0`, with `M_0 = 1`. -/
theorem exAE_moment_M (K : ℝ) (μ : Measure Circle)
    (hμ : IsProbabilityMeasure μ ∧ μ.map (fun z ↦ z⁻¹) = μ ∧
      ∀ n : ℕ, 1 ≤ n → ∫ z : Circle, ((z : ℂ) ^ n).re ∂μ = -(n : ℝ) * mayerCoeff n K)
    (n : ℕ) :
    ∫ z : Circle, ((1 + (z : ℂ).re) / 2) ^ n ∂μ = exAE_M n K := by
  have hprob := hμ.1
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp [exAE_M]
  · exact (exAE_moment_identity K μ hμ n hpos).2

/-- For `K ≥ 0` there is an inversion-invariant probability measure on the unit circle whose
cosine moments are the `q_m(y)` and whose folded moments are the `M_n(K)`: the Lee–Yang measure
of the library. -/
theorem exAE_moment_exists (K : ℝ) (hK : 0 ≤ K) :
    ∃ μ : Measure Circle, IsProbabilityMeasure μ ∧ μ.map (fun z ↦ z⁻¹) = μ ∧
      (∀ m : ℕ, 1 ≤ m → ∫ z : Circle, ((z : ℂ) ^ m).re ∂μ = aeval (exAE_y K) (exAE_q m)) ∧
      ∀ n : ℕ, ∫ z : Circle, ((1 + (z : ℂ).re) / 2) ^ n ∂μ = exAE_M n K := by
  obtain ⟨μ, hμ⟩ := exists_leeYang_measure K hK
  exact ⟨μ, hμ.1, hμ.2.1, fun m hm ↦ exAE_q_moment K μ hμ m hm, fun n ↦ exAE_moment_M K μ hμ n⟩

end Ising3D
