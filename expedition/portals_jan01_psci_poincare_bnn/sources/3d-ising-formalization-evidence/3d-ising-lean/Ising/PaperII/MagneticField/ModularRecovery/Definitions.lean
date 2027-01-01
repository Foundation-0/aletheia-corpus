import Ising.PaperII.Moments.Heights.Height

/-!
# Stage ExAJ: the moment polynomials in the `(1 - y)` basis (definitions and basic facts)

Source: `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, section
"The finite transform into global moment polynomials", tex l.832-841 (inventory entry J76):

"put `B_n(y) = Σ_{j=0}^{2n} β_{n,j} (1 - y)^j`, `b*_{n,j} = [d^j] B_n(1 - 4d) = 4^j β_{n,j}`".

* `exAJ_beta n j` is `β_{n,j}`, the coefficient of `(1 - y)^j` of `B_n = exAE_B n`, defined as
  the coefficient of `X^j` of `B_n(1 - X)`;
* `exAJ_bstar n j` is `b*_{n,j} = [d^j] B_n(1 - 4d)`;
* `exAJ_B_expansion`, `exAJ_beta_unique`: for `n ≥ 1`, `B_n = Σ_{j ≤ 2n} β_{n,j} (1 - y)^j`,
  and the coefficients of any such expansion are the `β_{n,j}` (so the definition is the
  paper's);
* `exAJ_bstar_eq`: `b*_{n,j} = 4^j β_{n,j}`; `exAJ_bstar_expansion`:
  `B_n(1 - 4d) = Σ_{j ≤ 2n} b*_{n,j} d^j`;
* `exAJ_beta_eq_zero`, `exAJ_bstar_eq_zero`: both vanish for `j > 2n`;
* `exAJ_bstarExt`: the array `b*` "extended by zero at `n = 0` and `j > 2n`" (tex l.855); for
  `n ≥ 1` it is `exAJ_bstar` itself (`exAJ_bstarExt_of_pos`);
* `exAJ_B_coeff`: the integer binomial change of basis
  `[y^k] B_n = Σ_{j ≤ 2n} β_{n,j} (-1)^k binom(j, k)`.

The generic statements about the change of basis `y ↦ 1 - y` hold for every polynomial over a
commutative ring (`exAJ_comp_one_sub`, `exAJ_basis_expansion`, `exAJ_basis_unique`,
`exAJ_comp_scale`, `exAJ_coeff_one_sub_pow`). Nothing is evaluated at numerals.
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The coefficient `β_{n,j}` of `(1 - y)^j` in the moment polynomial
`B_n(y) = Σ_j β_{n,j} (1 - y)^j` (tex l.834): the coefficient of `X^j` of `B_n(1 - X)`. That
these are the coefficients of the expansion, and the only ones, is `exAJ_B_expansion` and
`exAJ_beta_unique`. -/
def exAJ_beta (n j : ℕ) : ℤ := ((exAE_B n).comp (1 - X)).coeff j

/-- The scaled coefficient `b*_{n,j} = [d^j] B_n(1 - 4d)` (tex l.835), `d = (1 - y)/4` being the
thermal variable of (ons:temperature). It equals `4^j β_{n,j}` (`exAJ_bstar_eq`). -/
def exAJ_bstar (n j : ℕ) : ℤ := ((exAE_B n).comp (1 - 4 * X)).coeff j

/-! ### The change of basis `y ↦ 1 - y` for a general polynomial -/

/-- The substitution `y ↦ 1 - y` is an involution of the polynomial ring. -/
theorem exAJ_comp_one_sub {R : Type*} [CommRing R] (P : R[X]) :
    (P.comp (1 - X)).comp (1 - X) = P := by
  rw [comp_assoc, sub_comp, one_comp, X_comp, sub_sub_cancel, comp_X]

/-- A polynomial `P` of degree at most `N` is `Σ_{j ≤ N} c_j (1 - X)^j`, where `c_j` is the
coefficient of `X^j` of `P(1 - X)`. -/
theorem exAJ_basis_expansion {R : Type*} [CommRing R] (P : R[X]) (N : ℕ)
    (hN : P.natDegree ≤ N) :
    P = ∑ j ∈ Finset.range (N + 1), C ((P.comp (1 - X)).coeff j) * (1 - X) ^ j := by
  have h1 : (1 - X : R[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp [natDegree_X_le])
  have hdeg : (P.comp (1 - X)).natDegree < N + 1 := by
    have h2 := natDegree_comp_le (p := P) (q := 1 - X)
    have h3 : P.natDegree * (1 - X : R[X]).natDegree ≤ P.natDegree * 1 :=
      Nat.mul_le_mul_left _ h1
    omega
  have h4 := congrArg (fun Q : R[X] ↦ Q.comp (1 - X))
    (as_sum_range' (P.comp (1 - X)) (N + 1) hdeg)
  simp only [exAJ_comp_one_sub, sum_comp, monomial_comp] at h4
  exact h4

/-- Uniqueness of the expansion in powers of `1 - X`: if `P = Σ_{j ≤ N} c_j (1 - X)^j`, then the
coefficient of `X^j` of `P(1 - X)` is `c_j` for `j ≤ N` and `0` for `j > N`. -/
theorem exAJ_basis_unique {R : Type*} [CommRing R] (P : R[X]) (N : ℕ) (c : ℕ → R)
    (h : P = ∑ j ∈ Finset.range (N + 1), C (c j) * (1 - X) ^ j) (j : ℕ) :
    (P.comp (1 - X)).coeff j = if j ≤ N then c j else 0 := by
  have h2 : P.comp (1 - X) = ∑ i ∈ Finset.range (N + 1), C (c i) * X ^ i := by
    rw [h, sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comp, C_comp, pow_comp, sub_comp, one_comp, X_comp, sub_sub_cancel]
  rw [h2, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (N + 1)) j c]
  simp

/-- The coefficient of `X^j` of `P(1 - 4X)` is `4^j` times that of `P(1 - X)`. -/
theorem exAJ_comp_scale (P : ℤ[X]) (j : ℕ) :
    (P.comp (1 - 4 * X)).coeff j = 4 ^ j * (P.comp (1 - X)).coeff j := by
  have h : (1 - 4 * X : ℤ[X]) = (1 - X : ℤ[X]).comp (C 4 * X) := by
    rw [sub_comp, one_comp, X_comp]
    rfl
  rw [h, ← comp_assoc, comp_C_mul_X_coeff, mul_comm]

/-- The coefficient of `X^k` of `(1 - X)^j` is `(-1)^k binom(j, k)`. -/
theorem exAJ_coeff_one_sub_pow {R : Type*} [CommRing R] (j k : ℕ) :
    ((1 - X : R[X]) ^ j).coeff k = (-1) ^ k * (j.choose k : R) := by
  have h : (1 - X : R[X]) ^ j = ((1 + X : R[X]) ^ j).comp (C (-1) * X) := by
    rw [pow_comp, add_comp, one_comp, X_comp]
    congr 1
    rw [C_neg, C_1]
    ring
  rw [h, comp_C_mul_X_coeff, coeff_one_add_X_pow, mul_comm]

/-! ### The coefficients `β_{n,j}` and `b*_{n,j}` -/

/-- **`b*_{n,j} = 4^j β_{n,j}`** (tex l.835), for all `n` and `j`. -/
theorem exAJ_bstar_eq (n j : ℕ) : exAJ_bstar n j = 4 ^ j * exAJ_beta n j :=
  exAJ_comp_scale (exAE_B n) j

/-- `4^j` divides `b*_{n,j}` (tex l.3943). -/
theorem exAJ_four_pow_dvd_bstar (n j : ℕ) : (4 : ℤ) ^ j ∣ exAJ_bstar n j :=
  ⟨exAJ_beta n j, exAJ_bstar_eq n j⟩

/-- **The expansion `B_n(y) = Σ_{j=0}^{2n} β_{n,j} (1 - y)^j`** (tex l.834), for `n ≥ 1`. -/
theorem exAJ_B_expansion (n : ℕ) (hn : 1 ≤ n) :
    exAE_B n = ∑ j ∈ Finset.range (2 * n + 1), C (exAJ_beta n j) * (1 - X) ^ j :=
  exAJ_basis_expansion (exAE_B n) (2 * n) (exAE_height_divisibility n hn).2

/-- The `β_{n,j}` are the only coefficients of an expansion of `B_n` in powers of `1 - y`: if
`B_n = Σ_{j ≤ N} c_j (1 - y)^j`, then `c_j = β_{n,j}` for `j ≤ N`. -/
theorem exAJ_beta_unique (n N : ℕ) (c : ℕ → ℤ)
    (h : exAE_B n = ∑ j ∈ Finset.range (N + 1), C (c j) * (1 - X) ^ j) (j : ℕ) (hj : j ≤ N) :
    exAJ_beta n j = c j := by
  rw [exAJ_beta, exAJ_basis_unique (exAE_B n) N c h j]
  simp only [hj, ↓reduceIte]

/-- `β_{n,j} = 0` for `j > 2n` (`n ≥ 1`), because `deg B_n ≤ 2n`. -/
theorem exAJ_beta_eq_zero (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : 2 * n < j) :
    exAJ_beta n j = 0 := by
  rw [exAJ_beta, exAJ_basis_unique (exAE_B n) (2 * n) _ (exAJ_B_expansion n hn) j]
  simp only [show ¬ j ≤ 2 * n by omega, ↓reduceIte]

/-- `b*_{n,j} = 0` for `j > 2n` (`n ≥ 1`): the paper's array "extended by zero at `j > 2n`"
(tex l.855) is the array `exAJ_bstar` itself on `n ≥ 1`. -/
theorem exAJ_bstar_eq_zero (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : 2 * n < j) :
    exAJ_bstar n j = 0 := by
  rw [exAJ_bstar_eq, exAJ_beta_eq_zero n hn j hj, mul_zero]

/-- The array `b*_{n,j}` "extended by zero at `n = 0` and `j > 2n`" of Theorem field:transform
(tex l.855): the two-index array whose joint automaticity modulo `2^p` is clause (d) of that
statement (stage ExAN). -/
def exAJ_bstarExt (n j : ℕ) : ℤ := if n = 0 ∨ 2 * n < j then 0 else exAJ_bstar n j

/-- For `n ≥ 1` the extended array is `b*_{n,j}` for EVERY `j`: the coefficients with `j > 2n`
vanish by themselves. -/
theorem exAJ_bstarExt_of_pos (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    exAJ_bstarExt n j = exAJ_bstar n j := by
  unfold exAJ_bstarExt
  by_cases hj : 2 * n < j
  · simp only [hj, or_true, ↓reduceIte, exAJ_bstar_eq_zero n hn j hj]
  · simp only [show ¬ (n = 0 ∨ 2 * n < j) by omega, ↓reduceIte]

/-- The extended array vanishes at `n = 0` (by definition). -/
theorem exAJ_bstarExt_zero_left (j : ℕ) : exAJ_bstarExt 0 j = 0 := by
  simp only [exAJ_bstarExt, true_or, ↓reduceIte]

/-- The image of the extended array in a commutative ring `R` (for the residues modulo `2^p`:
`R = ZMod (2^p)`). -/
theorem exAJ_bstarExt_cast (R : Type*) [CommRing R] (n j : ℕ) :
    ((exAJ_bstarExt n j : ℤ) : R) =
      if n = 0 ∨ 2 * n < j then 0 else ((exAJ_bstar n j : ℤ) : R) := by
  unfold exAJ_bstarExt
  split_ifs
  · exact Int.cast_zero
  · rfl

/-- **`B_n(1 - 4d) = Σ_{j=0}^{2n} b*_{n,j} d^j`** (tex l.835), for `n ≥ 1`. -/
theorem exAJ_bstar_expansion (n : ℕ) (hn : 1 ≤ n) :
    (exAE_B n).comp (1 - 4 * X) = ∑ j ∈ Finset.range (2 * n + 1), C (exAJ_bstar n j) * X ^ j := by
  ext j
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (2 * n + 1)) j fun i ↦ exAJ_bstar n i]
  by_cases hj : j ≤ 2 * n
  · simp only [Finset.mem_range, Nat.lt_succ_iff, hj, ↓reduceIte]
    rfl
  · have h0 := exAJ_bstar_eq_zero n hn j (by omega)
    rw [exAJ_bstar] at h0
    simp only [Finset.mem_range, Nat.lt_succ_iff, hj, ↓reduceIte, h0]

/-- **The integer binomial change of basis** (tex l.857, l.3943): for `n ≥ 1` and every `k`,
`[y^k] B_n = Σ_{j=0}^{2n} β_{n,j} (-1)^k binom(j, k)`. -/
theorem exAJ_B_coeff (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (exAE_B n).coeff k = ∑ j ∈ Finset.range (2 * n + 1),
      exAJ_beta n j * ((-1) ^ k * (Nat.choose j k : ℤ)) := by
  conv_lhs => rw [exAJ_B_expansion n hn]
  rw [finsetSum_coeff]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_C_mul, exAJ_coeff_one_sub_pow]

end

end Ising3D
