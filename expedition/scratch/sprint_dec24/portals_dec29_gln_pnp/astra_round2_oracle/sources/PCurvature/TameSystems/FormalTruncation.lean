import PCurvature.Defs
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

noncomputable section
namespace PCurvatureTheory
open Matrix Polynomial
open scoped PowerSeries
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] {u : K[X]} {B : Matrix ι ι K[X]}

theorem Puiseux.exists_truncation (h : Puiseux u B) (hu : u ≠ 0) : ∃ ε : ι → ℚ, ∀ n : ℕ, ∃ (G N : Matrix ι ι K[X]) (d : K[X]),
    G.det ≠ 0 ∧ d.eval 0 ≠ 0 ∧
      ∀ a b, d * ((B * G) a b - u * (X * derivative (G a b) + G a b * C (ε b : K))) = u * X ^ n * (G * N) a b := by
  obtain ⟨H, ε, ne, h⟩ := h
  refine ⟨ε, fun n => ?_⟩
  obtain ⟨m, w, w0, hw⟩ : ∃ (m : ℕ) (w : K⟦X⟧), w.constantCoeff ≠ 0 ∧ .X ^ m * w = (u : K⟦X⟧) * H.det :=
    ⟨_, _, PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.2 (mul_ne_zero (by simpa) ne), PowerSeries.X_pow_order_mul_divXPowOrder⟩
  have dvd {k : ℕ} {p : K[X]} (h : .X ^ k ∣ (p : K⟦X⟧)) : X ^ k ∣ p := by simpa [PowerSeries.X_pow_dvd_iff, X_pow_dvd_iff] using h
  obtain ⟨G, T, hG⟩ : ∃ (G : Matrix ι ι K[X]) (T : ι → ι → K⟦X⟧), ∀ a b, H a b = .X ^ (m + n + 1) * T a b + (G a b : K⟦X⟧) :=
    ⟨_, _, fun a b => PowerSeries.eq_X_pow_mul_shift_add_trunc _ (H a b)⟩
  obtain ⟨c, hc⟩ : .X ^ (m + n + 1) ∣ ((G.det : K[X]) : K⟦X⟧) - H.det := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← coeToPowerSeries.ringHom_apply, RingHom.map_det, RingHom.map_det, RingHom.map_det]
    congr 1; ext a b : 1
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨-T a b, by simp [hG]⟩)
  have e : ((u * G.det : K[X]) : K⟦X⟧) = .X ^ m * (w + .X ^ (n + 1) * (u : K⟦X⟧) * c) := by
    rw [Polynomial.coe_mul]; linear_combination (u : K⟦X⟧) * hc - hw
  obtain ⟨d, hd⟩ := dvd ⟨_, e⟩
  have d0 : d.eval 0 ≠ 0 := by
    rw [hd, Polynomial.coe_mul, Polynomial.coe_pow, coe_X] at e
    have := congr(PowerSeries.constantCoeff $(mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) e))
    rw [← coeff_zero_eq_eval_zero]; exact ne_of_eq_of_ne (by simpa using this) w0
  have (a b : ι) : X ^ (m + n + 1) ∣ (B * G) a b - u * (X * derivative (G a b) + G a b * C (ε b : K)) := by
    have e := congr($h a b)
    simp only [Matrix.smul_apply, Matrix.add_apply, mul_diagonal] at e
    simp only [Matrix.map_apply, mul_apply, hG, smul_eq_mul, map_add, Derivation.leibniz, Derivation.leibniz_pow, PowerSeries.derivative_X,
      PowerSeries.derivative_coe, Nat.add_sub_cancel, nsmul_eq_mul, mul_add ((B _ _ : K[X]) : K⟦X⟧), Finset.sum_add_distrib,
      mul_left_comm ((B _ _ : K[X]) : K⟦X⟧), ← Finset.mul_sum, show algebraMap ℚ K⟦X⟧ (ε b) = .C (ε b : K) by simp [PowerSeries.algebraMap_apply]] at e
    have s : (((B * G) a b : K[X]) : K⟦X⟧) = ∑ k, (B a k : K⟦X⟧) * (G k b : K⟦X⟧) := by
      rw [← coeToPowerSeries.ringHom_apply, RingHom.map_matrix_mul]; rfl
    refine dvd ⟨(u : K⟦X⟧) * (.X * PowerSeries.derivative (T a b) + (m + n + 1 : ℕ) * T a b + T a b * .C (ε b : K)) - ∑ k, (B a k : K⟦X⟧) * T k b, ?_⟩
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_add, coe_X, coe_C, s]
    linear_combination -e
  choose R hR using this
  refine ⟨G, (X : K[X]) • (G.adjugate * .of R), d, fun z => d0 ?_, d0, fun a b => ?_⟩
  · rw [z, mul_zero, zero_eq_mul] at hd; simp [hd.resolve_left (by simp)]
  · rw [Matrix.mul_smul, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul, hR]
    simp only [Matrix.smul_apply, smul_eq_mul, of_apply]
    linear_combination -X ^ (n + 1) * R a b * hd

end PCurvatureTheory
