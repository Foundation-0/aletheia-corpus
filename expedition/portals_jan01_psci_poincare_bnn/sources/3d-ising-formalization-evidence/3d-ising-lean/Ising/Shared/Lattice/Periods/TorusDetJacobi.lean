import Ising.Shared.Foundations.Prelude

/-!
# The logarithmic derivative of `det (1 - tA)`

For a square matrix `A` over a commutative ring `R` the polynomial `det (1 - tA) ∈ R[t]`
satisfies, in `R⟦t⟧`,

`t · d/dt det (1 - tA) = -(∑_{m ≥ 1} tr (A ^ m) t ^ m) · det (1 - tA)`

(`torusDet_logDeriv`); over `ℚ` this says `det (1 - tA) = exp (-∑_{m ≥ 1} tr (A ^ m) t ^ m / m)`.

The proof is the classical one through the adjugate:

* `torusDet_derivative_det`, **Jacobi's formula** `(det M)' = tr (adj M · M')` for a square
  matrix `M` of polynomials, obtained from the Leibniz expansion of the determinant and Cramer's
  rule;
* `torusDet_adjugate_geom`, the truncated Neumann series
  `adj (1 - Y) = det (1 - Y) · ∑_{k < K} Y ^ k + adj (1 - Y) · Y ^ K`, a consequence of
  `adj (1 - Y) · (1 - Y) = det (1 - Y)`;
* `torusDet_X_mul_derivative_det`, the resulting polynomial identity with an explicit remainder
  divisible by `t ^ (K + 1)`.
-/

open Polynomial

namespace Ising3D

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- **Jacobi's formula** for a square matrix `M` of polynomials:
`(det M)' = tr (adj M · M')`, where `M'` is the entrywise derivative. -/
theorem torusDet_derivative_det (M : Matrix n n R[X]) :
    derivative M.det = (M.adjugate * M.map (derivative : R[X] → R[X])).trace := by
  have hcol : ∀ j : n, (M.adjugate * M.map (derivative : R[X] → R[X])) j j =
      (M.updateCol j fun i ↦ derivative (M i j)).det := by
    intro j
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    rfl
  have hprod : ∀ (σ : Equiv.Perm n) (j : n),
      ∏ i, (M.updateCol j fun i ↦ derivative (M i j)) (σ i) i =
        (∏ i ∈ Finset.univ.erase j, M (σ i) i) * derivative (M (σ j) j) := by
    intro σ j
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Matrix.updateCol_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]
  rw [Matrix.trace, Finset.sum_congr rfl fun j _ ↦ (Matrix.diag_apply _ j).trans (hcol j)]
  simp only [Matrix.det_apply', hprod]
  rw [derivative_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [derivative_intCast_mul, derivative_prod_finset, Finset.mul_sum]

/-- **Truncated Neumann series for the adjugate**: for a square matrix `Y` over a commutative
ring, `adj (1 - Y) = det (1 - Y) · ∑_{k < K} Y ^ k + adj (1 - Y) · Y ^ K`. -/
theorem torusDet_adjugate_geom {S : Type*} [CommRing S] (Y : Matrix n n S) (K : ℕ) :
    (1 - Y).adjugate =
      (1 - Y).det • ∑ k ∈ Finset.range K, Y ^ k + (1 - Y).adjugate * Y ^ K := by
  have h1 : (1 - Y).det • ∑ k ∈ Finset.range K, Y ^ k =
      (1 - Y).adjugate * ((1 - Y) * ∑ k ∈ Finset.range K, Y ^ k) := by
    rw [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
  rw [h1, mul_neg_geom_sum, mul_sub, mul_one, sub_add_cancel]

/-- The coefficients of the truncated trace series `∑_{l < K} t ^ (l + 1) · c_{l + 1}` below
order `K + 1`. -/
theorem torusDet_coeff_truncSum (c : ℕ → R) (K j : ℕ) (hj : j ≤ K) :
    (∑ l ∈ Finset.range K, (X : R[X]) ^ (l + 1) * C (c (l + 1))).coeff j =
      if j = 0 then 0 else c j := by
  rw [finsetSum_coeff]
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simp
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      rw [coeff_X_pow_mul', coeff_C]
      split_ifs with h1 h2
      · exact absurd (by omega : l = i) hl
      · rfl
      · rfl
    · intro hi
      exact absurd (Finset.mem_range.2 (by omega)) hi

/-- **The polynomial form of the logarithmic derivative of `det (1 - tA)`**: for every `K`,
`t · (det (1 - tA))' = -det (1 - tA) · ∑_{l < K} tr (A ^ (l + 1)) t ^ (l + 1) - t ^ (K + 1) · r`
with the explicit remainder `r = tr (adj (1 - tA) · A ^ (K + 1))`. -/
theorem torusDet_X_mul_derivative_det (A : Matrix n n R) (K : ℕ) :
    X * derivative (1 - (X : R[X]) • A.map C).det =
      -((1 - (X : R[X]) • A.map C).det *
          ∑ l ∈ Finset.range K, (X : R[X]) ^ (l + 1) * C (A ^ (l + 1)).trace) -
        X ^ (K + 1) * ((1 - (X : R[X]) • A.map C).adjugate * A.map C ^ (K + 1)).trace := by
  set Y : Matrix n n R[X] := (X : R[X]) • A.map C with hY
  have hmap : (1 - Y).map (derivative : R[X] → R[X]) = -(A.map C) := by
    ext i j
    simp [hY, Matrix.one_apply, apply_ite (derivative : R[X] → R[X])]
  have hpow : ∀ k : ℕ, (Y ^ k).trace = (X : R[X]) ^ k * C (A ^ k).trace := by
    intro k
    have h1 : A.map C ^ k = (A ^ k).map (C : R → R[X]) :=
      (map_pow (C : R →+* R[X]).mapMatrix A k).symm
    have h2 : ((A ^ k).map (C : R → R[X])).trace = C (A ^ k).trace :=
      (AddMonoidHom.map_trace (C : R →+* R[X]).toAddMonoidHom (A ^ k)).symm
    rw [hY, _root_.smul_pow, Matrix.trace_smul, h1, h2, smul_eq_mul]
  have hB : (1 - Y).adjugate * Y =
      (1 - Y).det • ∑ l ∈ Finset.range K, Y ^ (l + 1) + (1 - Y).adjugate * Y ^ (K + 1) := by
    conv_lhs => rw [torusDet_adjugate_geom Y K]
    rw [add_mul, Matrix.smul_mul, Finset.sum_mul, mul_assoc, ← pow_succ]
    simp only [pow_succ]
  have hrem : ((1 - Y).adjugate * Y ^ (K + 1)).trace =
      (X : R[X]) ^ (K + 1) * ((1 - Y).adjugate * A.map C ^ (K + 1)).trace := by
    rw [hY, _root_.smul_pow, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hXY : (X : R[X]) * ((1 - Y).adjugate * -(A.map C)).trace =
      -((1 - Y).adjugate * Y).trace := by
    rw [hY, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_neg, Matrix.trace_neg, smul_eq_mul,
      mul_neg]
  rw [torusDet_derivative_det, hmap, hXY, hB, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_sum, hrem, smul_eq_mul]
  simp only [hpow]
  ring

/-- **The logarithmic derivative of `det (1 - tA)`**: in `R⟦t⟧`,
`t · d/dt det (1 - tA) = -(∑_{m ≥ 1} tr (A ^ m) t ^ m) · det (1 - tA)`. -/
theorem torusDet_logDeriv (A : Matrix n n R) :
    (PowerSeries.X : PowerSeries R) *
        PowerSeries.derivative (((1 - (X : R[X]) • A.map C).det : R[X]) : PowerSeries R) =
      -(PowerSeries.mk fun m ↦ if m = 0 then 0 else (A ^ m).trace) *
        (((1 - (X : R[X]) • A.map C).det : R[X]) : PowerSeries R) := by
  ext k
  rw [PowerSeries.derivative_coe, ← Polynomial.coe_X, ← Polynomial.coe_mul,
    Polynomial.coeff_coe, torusDet_X_mul_derivative_det A k, coeff_sub, coeff_neg,
    coeff_X_pow_mul', neg_mul, map_neg, mul_comm (PowerSeries.mk _), PowerSeries.coeff_mul,
    coeff_mul]
  simp only [show ¬ k + 1 ≤ k by omega, ↓reduceIte, sub_zero, neg_inj]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [torusDet_coeff_truncSum (fun m ↦ (A ^ m).trace) k p.2 (by omega), PowerSeries.coeff_mk,
    Polynomial.coeff_coe]

/-- The constant coefficient of `det (1 - tA)` is `1`. -/
theorem torusDet_coeff_zero (A : Matrix n n R) :
    (1 - (X : R[X]) • A.map C).det.coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det]
  have h : (evalRingHom (0 : R)).mapMatrix (1 - (X : R[X]) • A.map C) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [h, Matrix.det_one]

/-- The polynomial `det (1 - tA)` is compatible with a change of coefficients. -/
theorem torusDet_map_det {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix n n R) :
    (1 - (X : R[X]) • A.map C).det.map f = (1 - (X : S[X]) • (A.map f).map C).det := by
  rw [← coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j : 1
  simp [Matrix.one_apply, apply_ite]

end Ising3D
