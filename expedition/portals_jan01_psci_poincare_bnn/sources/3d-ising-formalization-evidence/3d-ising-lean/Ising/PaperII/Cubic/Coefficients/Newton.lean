import Ising.PaperII.Cubic.Coefficients.Definitions

/-!
# The logarithmic determinant identity (stage AG, Lemma 7.4)

`manuscript/cubic_ising_ams.tex`, tex 1564-1628 (`bulk:newton`). For a sequence `a₁, a₂, …` in a
commutative `ℚ`-algebra `R` (in particular in a field of characteristic zero) and
`A(u) = 1 + Σ_{j ≥ 1} a_j u^j`:

* `cubAG_newton`: `n [uⁿ] log A(u) = (-1)^{n-1} det 𝒩_n(a₁, …, a_n)` for `n ≥ 1`.

Helpers: `cubAG_nw_deriv_log_mul` (`(log A)' A = A'`), `cubAG_nw_coeff_rec` (its coefficients,
the Newton recursion) and `cubAG_nw_seqExt_sub` (the extended sequence via the coefficients of
`A`).

Proof (as in the paper): the coefficients `d_k = k [u^k] log A` of `u A'(u) / A(u)` solve the
unitriangular Toeplitz system `T_n d = (a₁, 2a₂, …, n a_n)`; Cramer's rule gives `d_n` as the
determinant of `T_n` with its last column replaced, and moving that column to the front costs
the sign `(-1)^{n-1}`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset PowerSeries

/-! ### Helpers: the logarithmic derivative and its coefficients -/

/-- The logarithmic derivative identity `(log A)' · A = A'` for a power series `A` with constant
term `1` over a commutative `ℚ`-algebra, where `log A = (log (1 + X)).subst (A - 1)`. -/
theorem cubAG_nw_deriv_log_mul {R : Type*} [CommRing R] [Algebra ℚ R] (A : PowerSeries R)
    (hA : constantCoeff A = 1) :
    d⁄dX ((log R).subst (A - 1) : PowerSeries R) * A = d⁄dX A := by
  have hA1 : constantCoeff (A - 1) = 0 := by simp [hA]
  have h1 : HasSubst (A - 1) := HasSubst.of_constantCoeff_zero' hA1
  have hinv : (d⁄dX (log R)).subst (A - 1) * A = 1 := by
    have h := congrArg (subst (A - 1)) (derivative_log_mul_one_add_X (A := R))
    rwa [← coe_substAlgHom h1, map_mul, map_add, map_one, coe_substAlgHom, subst_X h1,
      add_sub_cancel] at h
  rw [derivative_subst h1, map_sub, derivative_one, sub_zero, mul_right_comm, hinv, one_mul]

/-- The coefficient recursion behind Newton's identities: with `d_k = k [u^k] log A`,
`Σ_{p=0}^{r} d_{p+1} [u^{r-p}] A = (r + 1) [u^{r+1}] A` for every `r`, i.e. the coefficient of
`u^r` in `(log A)' · A = A'`. -/
theorem cubAG_nw_coeff_rec {R : Type*} [CommRing R] [Algebra ℚ R] (A : PowerSeries R)
    (hA : constantCoeff A = 1) (r : ℕ) :
    ∑ p ∈ range (r + 1), ((p : R) + 1) * coeff (p + 1) ((log R).subst (A - 1) : PowerSeries R) *
      coeff (r - p) A = ((r : R) + 1) * coeff (r + 1) A := by
  have h := congrArg (coeff r) (cubAG_nw_deriv_log_mul A hA)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_derivative] at h
  rw [mul_comm]
  convert h using 2 with p hp
  rw [coeff_derivative]
  ring

/-- The extended sequence at a difference of naturals: `a_{i-p} = [u^{i-p}] A(u)` for `p ≤ i`
(with `a₀ = 1`) and `a_{i-p} = 0` for `p > i`. -/
theorem cubAG_nw_seqExt_sub {R : Type*} [CommRing R] (a : ℕ → R) (i p : ℕ) :
    cubAG_seqExt a ((i : ℤ) - (p : ℤ)) =
      if p ≤ i then coeff (i - p) (cubAG_Aser a) else 0 := by
  unfold cubAG_seqExt cubAG_Aser
  rw [coeff_mk]
  by_cases hpi : p ≤ i
  · have h1 : ¬ ((i : ℤ) - (p : ℤ) < 0) := by omega
    by_cases h2 : p = i
    · subst h2; simp
    · have h3 : ((i : ℤ) - (p : ℤ)) ≠ 0 := by omega
      have h4 : i - p ≠ 0 := by omega
      have h5 : ((i : ℤ) - (p : ℤ)).toNat = i - p := by omega
      simp only [h1, h3, h4, hpi, h5, ↓reduceIte]
  · have h1 : ((i : ℤ) - (p : ℤ) < 0) := by omega
    simp only [h1, hpi, ↓reduceIte]

/-! ### The determinant identity -/

/-- **Logarithmic determinant identity** (Lemma 7.4, eq. `bulk:newton-eq`, tex 1585-1593):
`n [uⁿ] log A(u) = (-1)^{n-1} det 𝒩_n(a₁, …, a_n)` for `n ≥ 1`, over any commutative
`ℚ`-algebra. -/
theorem cubAG_newton {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (hn : 1 ≤ n) (a : ℕ → R) :
    (n : R) * PowerSeries.coeff n ((PowerSeries.log R).subst (cubAG_Aser a - 1)) =
      (-1) ^ (n - 1) * (cubAG_newtonMat n a).det := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  -- `L = log A`, the Toeplitz matrix `T i j = a_{i-j}`, `d p = d_{p+1}`, `b i = (i+1) a_{i+1}`
  have hA : constantCoeff (cubAG_Aser a) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, cubAG_Aser, coeff_mk]
    simp only [↓reduceIte]
  set L : PowerSeries R := (log R).subst (cubAG_Aser a - 1) with hL
  set T : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun i j ↦ cubAG_seqExt a ((i : ℤ) - (j : ℤ)) with hTdef
  set d : Fin (k + 1) → R := fun p ↦ ((p : R) + 1) * coeff ((p : ℕ) + 1) L with hd
  set b : Fin (k + 1) → R := fun i ↦ ((i : ℕ) + 1 : R) * a ((i : ℕ) + 1) with hbdef
  -- `T` is lower unitriangular
  have hT : T.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular T]
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      simp [hTdef, cubAG_seqExt]
    · intro i j hij
      have hij' : i < j := hij
      have : (i : ℤ) - (j : ℤ) < 0 := by have := Fin.lt_def.1 hij'; omega
      simp only [hTdef, Matrix.of_apply, cubAG_seqExt, this, ↓reduceIte]
  -- the Newton recursion `T d = b`
  have hb : b = fun i ↦ ∑ p, d p • T i p := by
    funext i
    have hi := i.isLt
    let f : ℕ → R := fun p ↦ ((p : R) + 1) * coeff (p + 1) L *
      (if p ≤ (i : ℕ) then coeff ((i : ℕ) - p) (cubAG_Aser a) else 0)
    have h1 : ∑ p, d p • T i p = ∑ p ∈ range (k + 1), f p := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [hd, hTdef, f, Matrix.of_apply, smul_eq_mul, cubAG_nw_seqExt_sub]
    have h2 : ∑ p ∈ range (k + 1), f p = ∑ p ∈ range ((i : ℕ) + 1), f p := by
      refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun p _ hp ↦ ?_).symm
      have : ¬ p ≤ (i : ℕ) := by simp at hp; omega
      simp only [f, this, ↓reduceIte, mul_zero]
    have h3 : ∑ p ∈ range ((i : ℕ) + 1), f p = ∑ p ∈ range ((i : ℕ) + 1),
        ((p : R) + 1) * coeff (p + 1) L * coeff ((i : ℕ) - p) (cubAG_Aser a) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have : p ≤ (i : ℕ) := by simp at hp; omega
      simp only [f, this, ↓reduceIte]
    have hrec := cubAG_nw_coeff_rec _ hA (i : ℕ)
    rw [← hL] at hrec
    rw [h1, h2, h3, hrec]
    simp [hbdef, cubAG_Aser]
  -- rotating the columns of `𝒩_n` moves its first column `b` to the last place
  have hM : (cubAG_newtonMat (k + 1) a).submatrix id (finRotate (k + 1)) =
      T.updateCol (Fin.last k) b := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.updateCol_apply, id]
    simp only [cubAG_newtonMat, Matrix.of_apply, coe_finRotate]
    by_cases hj : j = Fin.last k
    · simp [hj, hbdef]
    · simp only [hj, ↓reduceIte, Nat.add_one_ne_zero, hTdef, Matrix.of_apply]
      congr 1
      push_cast
      ring
  -- Cramer's rule in the form `det (T.updateCol last (T d)) = d_last det T`
  have hdet := congrArg Matrix.det hM
  rw [Matrix.det_permute', sign_finRotate, hb, Matrix.det_updateCol_sum, hT] at hdet
  have hs : ((((-1 : ℤˣ) ^ (k + 1 - 1) : ℤˣ) : ℤ) : R) = (-1) ^ k := by
    rw [Nat.add_sub_cancel]
    push_cast
    rfl
  rw [hs, smul_eq_mul, mul_one] at hdet
  have hdl : d (Fin.last k) = ((k + 1 : ℕ) : R) * coeff (k + 1) L := by simp [hd]
  rw [Nat.add_sub_cancel, ← hdl, ← hdet]

end

end Ising3D
