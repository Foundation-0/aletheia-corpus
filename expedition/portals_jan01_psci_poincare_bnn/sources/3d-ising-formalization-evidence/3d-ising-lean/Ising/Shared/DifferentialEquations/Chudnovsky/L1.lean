import Ising.Shared.DifferentialEquations.Chudnovsky.Definitions

/-!
# Chudnovsky's theorem over `ℚ`: size bounds for the `ℓ¹` norm

Triangle inequality, submultiplicativity, powers, products, Hasse derivatives, truncation and
the determinant bound for `chudL1`.
-/

open Polynomial

namespace Ising3D

/-- Triangle inequality for the `ℓ¹` norm. -/
theorem chudL1_add_le (p q : ℚ[X]) : chudL1 (p + q) ≤ chudL1 p + chudL1 q := by
  classical
  have hp : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
  have hq : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
  rw [chudL1_eq_sum_of_subset (Polynomial.support_add (p := p) (q := q)),
    chudL1_eq_sum_of_subset hp, chudL1_eq_sum_of_subset hq, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ by rw [coeff_add]; exact abs_add_le _ _

/-- The `ℓ¹` norm is invariant under negation. -/
@[simp] theorem chudL1_neg (p : ℚ[X]) : chudL1 (-p) = chudL1 p := by
  have h := chudL1_smul (-1) p
  rwa [neg_one_smul, abs_neg, abs_one, one_mul] at h

/-- Triangle inequality for finite sums. -/
theorem chudL1_sum_le {ι : Type*} (s : Finset ι) (p : ι → ℚ[X]) :
    chudL1 (∑ x ∈ s, p x) ≤ ∑ x ∈ s, chudL1 (p x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (chudL1_add_le _ _).trans (by gcongr)

/-- The `ℓ¹` norm of `1`. -/
@[simp] theorem chudL1_one : chudL1 1 = 1 := by
  rw [chudL1_eq_sum_range (N := 1) (by simp)]
  simp

/-- Truncating a polynomial does not increase the `ℓ¹` norm. -/
theorem chudL1_trunc_coe_le (m : ℕ) (p : ℚ[X]) :
    chudL1 (PowerSeries.trunc m (p : PowerSeries ℚ)) ≤ chudL1 p := by
  rw [chudL1_trunc, chudL1_eq_sum_range (N := max m (p.natDegree + 1))
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))]
  simp only [Polynomial.coeff_coe]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (le_max_left _ _)) fun _ _ _ ↦ abs_nonneg _

/-- Multiplying by a power of `X` does not change the `ℓ¹` norm. -/
theorem chudL1_X_pow_mul (i : ℕ) (q : ℚ[X]) : chudL1 (X ^ i * q) = chudL1 q := by
  have h1 : (X ^ i * q).natDegree < i + (q.natDegree + 1) :=
    lt_of_le_of_lt natDegree_mul_le (by
      have := natDegree_X_pow_le (R := ℚ) i
      omega)
  rw [chudL1_eq_sum_range h1, chudL1_eq_sum_range (Nat.lt_succ_self q.natDegree),
    Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range i, |(X ^ i * q).coeff x| = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hx' : ¬ i ≤ x := by
        have := Finset.mem_range.mp hx
        omega
      rw [coeff_X_pow_mul']
      simp only [hx', ↓reduceIte, abs_zero]
  rw [h2, zero_add]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [coeff_X_pow_mul']
    simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]

/-- **Submultiplicativity.** `|p q|₁ ≤ |p|₁ |q|₁`. -/
theorem chudL1_mul_le (p q : ℚ[X]) : chudL1 (p * q) ≤ chudL1 p * chudL1 q := by
  have h1 : p * q = ∑ i ∈ p.support, p.coeff i • (X ^ i * q) := by
    conv_lhs => rw [p.as_sum_support, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul, mul_assoc]
  rw [h1]
  refine (chudL1_sum_le _ _).trans (le_of_eq ?_)
  unfold chudL1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := chudL1_smul (p.coeff i) (X ^ i * q)
  rw [chudL1_X_pow_mul] at this
  exact this

/-- `|p ^ j|₁ ≤ |p|₁ ^ j`. -/
theorem chudL1_pow_le (p : ℚ[X]) (j : ℕ) : chudL1 (p ^ j) ≤ chudL1 p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact (chudL1_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (chudL1_nonneg p))

/-- `|∏ p_x|₁ ≤ ∏ |p_x|₁`. -/
theorem chudL1_prod_le {ι : Type*} (s : Finset ι) (p : ι → ℚ[X]) :
    chudL1 (∏ x ∈ s, p x) ≤ ∏ x ∈ s, chudL1 (p x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact (chudL1_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (chudL1_nonneg _))

/-- **Hasse derivatives.** `|p^[j]|₁ ≤ 2 ^ natDegree p · |p|₁`:
`coeff_k p^[j] = C(k+j, j) coeff_{k+j} p` and `C(k+j, j) ≤ 2 ^ (k+j) ≤ 2 ^ natDegree p` whenever
`coeff_{k+j} p ≠ 0`. -/
theorem chudL1_hasseDeriv_le (j : ℕ) (p : ℚ[X]) :
    chudL1 (hasseDeriv j p) ≤ 2 ^ p.natDegree * chudL1 p := by
  have h1 : (hasseDeriv j p).natDegree < p.natDegree + 1 :=
    lt_of_le_of_lt (natDegree_hasseDeriv_le p j) (by omega)
  have h2 : p.natDegree < j + (p.natDegree + 1) := by omega
  have h3 : ∑ k ∈ Finset.range (j + (p.natDegree + 1)), |p.coeff k| =
      ∑ x ∈ Finset.range j, |p.coeff x| +
        ∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff (j + k)| := Finset.sum_range_add _ _ _
  rw [chudL1_eq_sum_range h1, chudL1_eq_sum_range h2, h3]
  calc ∑ k ∈ Finset.range (p.natDegree + 1), |(hasseDeriv j p).coeff k|
      ≤ ∑ k ∈ Finset.range (p.natDegree + 1), 2 ^ p.natDegree * |p.coeff (j + k)| := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [hasseDeriv_coeff, abs_mul, Nat.abs_cast, Nat.add_comm k j]
        by_cases hk : j + k ≤ p.natDegree
        · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc (((j + k).choose j : ℕ) : ℚ) ≤ ((2 ^ (j + k) : ℕ) : ℚ) := by
                exact_mod_cast Nat.choose_le_two_pow _ _
            _ = (2 : ℚ) ^ (j + k) := by push_cast; rfl
            _ ≤ 2 ^ p.natDegree := pow_le_pow_right₀ (by norm_num) hk
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero, mul_zero, mul_zero]
    _ = 2 ^ p.natDegree * ∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff (j + k)| := by
        rw [Finset.mul_sum]
    _ ≤ 2 ^ p.natDegree * (∑ x ∈ Finset.range j, |p.coeff x| +
          ∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff (j + k)|) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- **Determinant bound.** If all entries of an `n × n` matrix of polynomials have `ℓ¹` norm at
most `β`, then `|det|₁ ≤ n! β^n` (`Matrix.det_apply`, `chudL1_sum_le`, `chudL1_prod_le`). -/
theorem chudL1_det_le {n : ℕ} (Zm : Matrix (Fin n) (Fin n) ℚ[X]) (β : ℚ)
    (hβ : ∀ a b, chudL1 (Zm a b) ≤ β) : chudL1 Zm.det ≤ n.factorial * β ^ n := by
  rw [Matrix.det_apply]
  calc chudL1 (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, Zm (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin n), chudL1 (Equiv.Perm.sign σ • ∏ i, Zm (σ i) i) :=
        chudL1_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), β ^ n := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have h1 : chudL1 (Equiv.Perm.sign σ • ∏ i, Zm (σ i) i) = chudL1 (∏ i, Zm (σ i) i) := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [h1]
        calc chudL1 (∏ i, Zm (σ i) i) ≤ ∏ i, chudL1 (Zm (σ i) i) := chudL1_prod_le _ _
          _ ≤ ∏ _i : Fin n, β :=
            Finset.prod_le_prod₀ (fun i _ ↦ chudL1_nonneg _) (fun i _ ↦ hβ _ _)
          _ = β ^ n := by simp
    _ = n.factorial * β ^ n := by simp [Fintype.card_perm]

end Ising3D
