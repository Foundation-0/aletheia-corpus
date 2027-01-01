import Ising.PaperII.ClosedForms.Onsager.Coefficients

/-!
# Stage NoGoH, part 4: positivity of the moments

For weights `w_i ≥ 0` and Laurent polynomials `a_i` that are real on the torus
(`noGoG_SelfAdjoint`), the moments `M_n = Σ_i w_i ⟨a_iⁿ⟩` (`noGoH_mom`) are the moments of a
positive measure on the real line. In the algebraic form of stage NoGoG
(`noGoG_hankel_nonneg`: `Σ_{p,q} ξ_p ξ_q ⟨a^{p+q+2}⟩ = ⟨b · b⟩ ≥ 0` for
`b = Σ_p ξ_p a^{p+1}`) this gives (`noGoH_hankel_mom_nonneg`)

`Σ_{p,q ≤ K} ξ_p ξ_q M_{p+q+2} = r` for a real number `r ≥ 0`, for all real `ξ_0, …, ξ_K`.

With `ξ` supported on the indices `1, 3, 5` only `M_4, M_6, M_8, M_10, M_12` occur
(`noGoH_form_three`): the matrix `[[M_4, M_6, M_8], [M_6, M_8, M_10], [M_8, M_10, M_12]]` is
positive semidefinite. When the moments are known real numbers this is a statement about real
quadratic forms (`noGoH_form_two_real`, `noGoH_form_three_real`), whose consequences are the
signs of the minors: `A ≥ 0` and `A C - B² ≥ 0` for the form of `[[A, B], [B, C]]`
(`noGoH_psd_two`), and the determinant of a positive semidefinite `3 × 3` Hankel matrix is
nonnegative (`noGoH_psd_three`, from `Matrix.PosSemidef.det_nonneg`).

No coefficient of the Ising model is used in this file.
-/

set_option autoImplicit false

namespace Ising3D

/-- **Positivity of the Hankel form of the moments.** For weights `w_i ≥ 0` and `a_i` real on
the torus, in any number of angles, and all real `ξ_0, …, ξ_K`, the complex number
`Σ_{p,q ≤ K} ξ_p ξ_q M_{p+q+2}` is a nonnegative real number. -/
theorem noGoH_hankel_mom_nonneg {m k : ℕ} {w : Fin k → ℝ} {a : Fin k → onsager_Angle m}
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, noGoG_SelfAdjoint (a i)) (K : ℕ) (ξ : ℕ → ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧
      ∑ p ∈ Finset.range (K + 1), ∑ q ∈ Finset.range (K + 1),
        ((ξ p * ξ q : ℝ) : ℂ) * noGoH_mom w a (p + q + 2) = (r : ℂ) := by
  choose r hr0 hr using fun l : Fin k ↦ noGoG_hankel_nonneg (ha l) K ξ
  refine ⟨∑ l, w l * r l, Finset.sum_nonneg fun l _ ↦ mul_nonneg (hw l) (hr0 l), ?_⟩
  simp only [noGoH_mom, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm, Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← hr l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  push_cast
  ring

/-- The Hankel form at `ξ = (0, x, 0, y, 0, z)`: the quadratic form of the matrix
`[[M_4, M_6, M_8], [M_6, M_8, M_10], [M_8, M_10, M_12]]` at `(x, y, z)` is a nonnegative real
number. -/
theorem noGoH_form_three {m k : ℕ} {w : Fin k → ℝ} {a : Fin k → onsager_Angle m}
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, noGoG_SelfAdjoint (a i)) (x y z : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧
      ((x * x : ℝ) : ℂ) * noGoH_mom w a 4 + ((y * y : ℝ) : ℂ) * noGoH_mom w a 8 +
        ((z * z : ℝ) : ℂ) * noGoH_mom w a 12 + ((2 * (x * y) : ℝ) : ℂ) * noGoH_mom w a 6 +
        ((2 * (x * z) : ℝ) : ℂ) * noGoH_mom w a 8 +
        ((2 * (y * z) : ℝ) : ℂ) * noGoH_mom w a 10 = (r : ℂ) := by
  obtain ⟨r, hr0, hr⟩ := noGoH_hankel_mom_nonneg hw ha 5
    (fun i ↦ if i = 1 then x else if i = 3 then y else if i = 5 then z else 0)
  refine ⟨r, hr0, ?_⟩
  rw [← hr]
  simp [Finset.sum_range_succ]
  ring

/-- If `M_4 = A`, `M_6 = B`, `M_8 = C` are real numbers, the quadratic form of
`[[A, B], [B, C]]` is nonnegative. -/
theorem noGoH_form_two_real {m k : ℕ} {w : Fin k → ℝ} {a : Fin k → onsager_Angle m}
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, noGoG_SelfAdjoint (a i)) {A B C : ℝ}
    (h4 : noGoH_mom w a 4 = (A : ℂ)) (h6 : noGoH_mom w a 6 = (B : ℂ))
    (h8 : noGoH_mom w a 8 = (C : ℂ)) (x y : ℝ) :
    0 ≤ x * x * A + y * y * C + 2 * (x * y) * B := by
  obtain ⟨r, hr0, hr⟩ := noGoH_form_three hw ha x y 0
  rw [h4, h6, h8] at hr
  have h : ((x * x * A + y * y * C + 2 * (x * y) * B : ℝ) : ℂ) = (r : ℂ) := by
    rw [← hr]
    push_cast
    ring
  rw [Complex.ofReal_injective h]
  exact hr0

/-- If `M_4 = A`, `M_6 = B`, `M_8 = C`, `M_10 = D`, `M_12 = E` are real numbers, the quadratic
form of the Hankel matrix `[[A, B, C], [B, C, D], [C, D, E]]` is nonnegative. -/
theorem noGoH_form_three_real {m k : ℕ} {w : Fin k → ℝ} {a : Fin k → onsager_Angle m}
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, noGoG_SelfAdjoint (a i)) {A B C D E : ℝ}
    (h4 : noGoH_mom w a 4 = (A : ℂ)) (h6 : noGoH_mom w a 6 = (B : ℂ))
    (h8 : noGoH_mom w a 8 = (C : ℂ)) (h10 : noGoH_mom w a 10 = (D : ℂ))
    (h12 : noGoH_mom w a 12 = (E : ℂ)) (x y z : ℝ) :
    0 ≤ x * x * A + y * y * C + z * z * E + 2 * (x * y) * B + 2 * (x * z) * C +
      2 * (y * z) * D := by
  obtain ⟨r, hr0, hr⟩ := noGoH_form_three hw ha x y z
  rw [h4, h6, h8, h10, h12] at hr
  have h : ((x * x * A + y * y * C + z * z * E + 2 * (x * y) * B + 2 * (x * z) * C +
      2 * (y * z) * D : ℝ) : ℂ) = (r : ℂ) := by
    rw [← hr]
    push_cast
    ring
  rw [Complex.ofReal_injective h]
  exact hr0

/-- A real quadratic form `A x² + 2B xy + C y²` that is nonnegative has `A ≥ 0` and
`A C - B² ≥ 0`. -/
theorem noGoH_psd_two {A B C : ℝ}
    (h : ∀ x y : ℝ, 0 ≤ x * x * A + y * y * C + 2 * (x * y) * B) :
    0 ≤ A ∧ 0 ≤ A * C - B ^ 2 := by
  have hA : 0 ≤ A := by
    have := h 1 0
    simpa using this
  have hC : 0 ≤ C := by
    have := h 0 1
    simpa using this
  refine ⟨hA, ?_⟩
  by_contra hneg
  rw [not_le] at hneg
  have h1 := h (-B) A
  have h2 := h C (-B)
  have h3 := h 1 (-B)
  have e1 : -B * -B * A + A * A * C + 2 * (-B * A) * B = A * (A * C - B ^ 2) := by ring
  have e2 : C * C * A + -B * -B * C + 2 * (C * -B) * B = C * (A * C - B ^ 2) := by ring
  rw [e1] at h1
  rw [e2] at h2
  have hA0 : A = 0 := by
    by_contra hA1
    have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA1)
    nlinarith
  have hC0 : C = 0 := by
    by_contra hC1
    have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC1)
    nlinarith
  rw [hA0, hC0] at h3 hneg
  nlinarith

/-- A real `3 × 3` Hankel matrix `[[A, B, C], [B, C, D], [C, D, E]]` whose quadratic form is
nonnegative has a nonnegative determinant `A C E + 2 B C D - C³ - A D² - B² E`. -/
theorem noGoH_psd_three {A B C D E : ℝ}
    (h : ∀ x y z : ℝ, 0 ≤ x * x * A + y * y * C + z * z * E + 2 * (x * y) * B +
      2 * (x * z) * C + 2 * (y * z) * D) :
    0 ≤ A * C * E + 2 * B * C * D - C ^ 3 - A * D ^ 2 - B ^ 2 * E := by
  have hH : (!![A, B, C; B, C, D; C, D, E] : Matrix (Fin 3) (Fin 3) ℝ).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hpsd : (!![A, B, C; B, C, D; C, D, E] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
    have h1 := h (v 0) (v 1) (v 2)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.star_apply, star_trivial]
    linarith
  have hdet := hpsd.det_nonneg
  rw [Matrix.det_fin_three] at hdet
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdet
  linarith

end Ising3D
