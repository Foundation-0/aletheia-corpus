import Ising.PaperII.Automata.GreenFunctions.Definitions

/-!
# Stage AK: the geometric expansion of the inverse of `A₀ + z A₁`

Let `A₀, A₁, B` be square matrices over a commutative ring `R` with `B A₀ = 1`. If a matrix `G`
over `R⟦z⟧` is a right inverse of `A₀ + z A₁`, then its coefficient matrices are
`[z^k] G = (-B A₁)^k B` (`cubAK_coeff_inv_geom`): the formal geometric expansion
`G = ∑_k (-z A₀⁻¹ A₁)^k A₀⁻¹` of the proof of Lemma `mod:lem-propagation`. The coefficient
matrices of a product are the Cauchy products of the coefficient matrices
(`cubAK_coeffMat_mul`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {R : Type*} [CommRing R] {n : Type*}

/-- The coefficient matrices of a product of matrices over `R⟦z⟧` are the Cauchy products of the
coefficient matrices. -/
theorem cubAK_coeffMat_mul [Fintype n] (M N : Matrix n n (PowerSeries R)) (k : ℕ) :
    (M * N).map (PowerSeries.coeff k) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        M.map (PowerSeries.coeff p.1) * N.map (PowerSeries.coeff p.2) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, PowerSeries.coeff_mul, Matrix.sum_apply]
  exact Finset.sum_comm

/-- The coefficients of `A G` for a constant matrix `A`: `[z^k] (A G) = A [z^k] G`. -/
theorem cubAK_coeffMat_C_mul [Fintype n] (A : Matrix n n R) (G : Matrix n n (PowerSeries R))
    (k : ℕ) :
    (A.map PowerSeries.C * G).map (PowerSeries.coeff k) = A * G.map (PowerSeries.coeff k) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, PowerSeries.coeff_C_mul]

/-- The coefficients of `z H`: `[z^{k+1}] (z H) = [z^k] H`. -/
theorem cubAK_coeffMat_X_smul_succ (H : Matrix n n (PowerSeries R)) (k : ℕ) :
    ((PowerSeries.X : PowerSeries R) • H).map (PowerSeries.coeff (k + 1)) =
      H.map (PowerSeries.coeff k) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, PowerSeries.coeff_succ_X_mul]

/-- The constant coefficient of `z H` vanishes. -/
theorem cubAK_coeffMat_X_smul_zero (H : Matrix n n (PowerSeries R)) :
    ((PowerSeries.X : PowerSeries R) • H).map (PowerSeries.coeff 0) = 0 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, PowerSeries.coeff_zero_X_mul,
    Matrix.zero_apply]

/-- The coefficients of the identity matrix over `R⟦z⟧`. -/
theorem cubAK_coeffMat_one [DecidableEq n] (k : ℕ) :
    (1 : Matrix n n (PowerSeries R)).map (PowerSeries.coeff k) = if k = 0 then 1 else 0 := by
  ext i j
  by_cases hk : k = 0
  · subst hk
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · by_cases h : i = j
    · simp [h, hk, PowerSeries.coeff_one]
    · simp [h, hk]

/-- **Geometric expansion.** If `B A₀ = 1` and `(A₀ + z A₁) G = 1` over `R⟦z⟧`, then the
coefficient of `z^k` in `G` is `(-B A₁)^k B`. -/
theorem cubAK_coeff_inv_geom [Fintype n] [DecidableEq n] (A₀ A₁ B : Matrix n n R) (hB : B * A₀ = 1)
    (G : Matrix n n (PowerSeries R))
    (hG : (A₀.map PowerSeries.C + (PowerSeries.X : PowerSeries R) • A₁.map PowerSeries.C) * G = 1)
    (k : ℕ) : G.map (PowerSeries.coeff k) = (-(B * A₁)) ^ k * B := by
  have hc : ∀ m, (A₀.map PowerSeries.C * G).map (PowerSeries.coeff m) +
      ((PowerSeries.X : PowerSeries R) • (A₁.map PowerSeries.C * G)).map (PowerSeries.coeff m) =
        if m = 0 then 1 else 0 := by
    intro m
    rw [← cubAK_coeffMat_one m, ← hG, Matrix.add_mul, Matrix.smul_mul]
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, map_add]
  induction k with
  | zero =>
    have h0 := hc 0
    simp only [cubAK_coeffMat_X_smul_zero, add_zero, cubAK_coeffMat_C_mul, ↓reduceIte] at h0
    rw [pow_zero, one_mul, ← Matrix.one_mul (G.map _), ← hB, Matrix.mul_assoc, h0,
      Matrix.mul_one]
  | succ k ih =>
    have h1 := hc (k + 1)
    simp only [cubAK_coeffMat_X_smul_succ, cubAK_coeffMat_C_mul, ih, Nat.succ_ne_zero k,
      ↓reduceIte] at h1
    have h2 : A₀ * G.map (PowerSeries.coeff (k + 1)) = -(A₁ * ((-(B * A₁)) ^ k * B)) :=
      eq_neg_of_add_eq_zero_left h1
    rw [← Matrix.one_mul (G.map _), ← hB, Matrix.mul_assoc, h2, pow_succ', Matrix.mul_neg,
      Matrix.neg_mul, Matrix.neg_mul]
    simp only [Matrix.mul_assoc]

end Ising3D
