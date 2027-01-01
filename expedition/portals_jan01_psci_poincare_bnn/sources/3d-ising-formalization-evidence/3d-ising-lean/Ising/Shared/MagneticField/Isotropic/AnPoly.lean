import Ising.Shared.Foundations.Prelude

/-!
# Coefficients of a polynomial bounded on the unit interval (locked statement)

A real polynomial of degree at most `N` with `|p| ≤ M` on `[0, 1]` has all coefficients bounded
by `M · 11^N`. Lagrange interpolation at the nodes `j/N`: `p = Σ_j p(j/N) ℓ_j`, and the
coefficient of `x^k` in `ℓ_j` is at most `2^N N^N / (j! (N - j)!)` in absolute value (every
coefficient of `Π_{i ≠ j} (x - i/N)` is at most `2^N`, and `Π_{i ≠ j} |j - i| = j! (N - j)!`),
so `|a_k| ≤ M · 2^N · 2^N · N^N / N! ≤ M · 2^N · 2^N · e^N ≤ M · 11^N`.
-/

open Polynomial

open scoped Nat

namespace Ising3D

/-- For reals `r i` with `|r i| ≤ 1` (`i ∈ t`), every coefficient of `∏_{i ∈ t} (X - r i)` is
at most `2 ^ |t|` in absolute value. -/
theorem isoFldP_abs_coeff_prod_le (t : Finset ℕ) (r : ℕ → ℝ) (hr : ∀ i ∈ t, |r i| ≤ 1)
    (k : ℕ) : |(∏ i ∈ t, (X - C (r i))).coeff k| ≤ 2 ^ t.card := by
  induction t using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a t ha ih =>
    have hra : |r a| ≤ 1 := hr a (Finset.mem_insert_self a t)
    have ih' := ih (fun i hi ↦ hr i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, sub_mul, coeff_sub,
      coeff_C_mul, pow_succ]
    have h2 : |r a * (∏ i ∈ t, (X - C (r i))).coeff k| ≤ 2 ^ t.card := by
      rw [abs_mul]
      calc |r a| * _ ≤ 1 * 2 ^ t.card := mul_le_mul hra (ih' k) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hpos : (0 : ℝ) ≤ 2 ^ t.card := by positivity
    cases k with
    | zero =>
      rw [coeff_X_mul_zero, zero_sub, abs_neg]
      linarith
    | succ k =>
      rw [coeff_X_mul]
      calc _ ≤ |_| + |_| := abs_sub _ _
        _ ≤ 2 ^ t.card + 2 ^ t.card := add_le_add (ih' k) h2
        _ = _ := by ring

/-- The product `∏_{0 ≤ i < j} |j - i|` of distances from `j` to the smaller naturals is `j!`. -/
theorem isoFldP_prod_range_abs_sub (j : ℕ) :
    ∏ i ∈ Finset.range j, |(j : ℝ) - i| = (j ! : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ', Nat.factorial_succ, Nat.cast_mul, ← ih]
    push_cast
    simp only [add_sub_add_right_eq_sub, sub_zero]
    rw [mul_comm, abs_of_nonneg (by positivity)]

/-- For naturals `j, m`, the product of the distances `|j - i|` over the nodes `i ≤ j + m`,
`i ≠ j`, equals `j! m!`. -/
theorem isoFldP_prod_erase_abs_sub (j m : ℕ) :
    ∏ i ∈ (Finset.range (j + m + 1)).erase j, |(j : ℝ) - i| = (j ! : ℝ) * (m ! : ℝ) := by
  induction m with
  | zero =>
    rw [Nat.add_zero, Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self,
      isoFldP_prod_range_abs_sub, Nat.factorial_zero, Nat.cast_one, mul_one]
  | succ m ih =>
    rw [show j + (m + 1) + 1 = (j + m + 1) + 1 by ring, Finset.range_add_one,
      Finset.erase_insert_of_ne (by omega), Finset.prod_insert (by simp), ih,
      Nat.factorial_succ]
    push_cast
    rw [show (j : ℝ) - (j + m + 1) = -(m + 1) by ring, abs_neg, abs_of_nonneg (by positivity)]
    ring

/-- **Coefficient bound.** If `p ∈ ℝ[x]` has degree at most `N` and `|p(x)| ≤ M` for
`0 ≤ x ≤ 1`, then `|a_k| ≤ M · 11^N` for every coefficient `a_k` of `p`. -/
theorem isoFldP_abs_coeff_le (p : ℝ[X]) (N : ℕ) (M : ℝ) (hN : p.natDegree ≤ N)
    (hM : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |p.eval x| ≤ M) (k : ℕ) :
    |p.coeff k| ≤ M * 11 ^ N := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl zero_le_one)
  set s : Finset ℕ := Finset.range (N + 1) with hs
  set v : ℕ → ℝ := fun i ↦ (i : ℝ) / N with hv
  have hvs : Set.InjOn v s := by
    intro i hi j hj hij
    simp only [hs, Finset.coe_range, Set.mem_Iio] at hi hj
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · omega
    · have hN' : (N : ℝ) ≠ 0 := by positivity
      simp only [hv] at hij
      rw [div_left_inj₀ hN'] at hij
      exact_mod_cast hij
  have hdeg : p.degree < s.card := by
    rw [hs, Finset.card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hN)
  have hv01 : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 1 := by
    intro i hi
    have hiN : i ≤ N := Finset.mem_range_succ_iff.mp hi
    refine ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hiN) (by positivity)⟩
  have hcard : ∀ j ∈ s, (s.erase j).card = N := by
    intro j hj
    rw [Finset.card_erase_of_mem hj, hs, Finset.card_range, Nat.add_sub_cancel]
  have hbasis : ∀ j ∈ s, |(Lagrange.basis s v j).coeff k| ≤
      2 ^ N * ((N : ℝ) ^ N / ((j ! : ℝ) * ((N - j)! : ℝ))) := by
    intro j hj
    have hjN : j ≤ N := Finset.mem_range_succ_iff.mp hj
    have hprod : Lagrange.basis s v j =
        C (∏ i ∈ s.erase j, (v j - v i)⁻¹) * ∏ i ∈ s.erase j, (X - C (v i)) := by
      rw [Lagrange.basis, map_prod, ← Finset.prod_mul_distrib]
      rfl
    rw [hprod, coeff_C_mul, abs_mul, mul_comm]
    have h1 : |(∏ i ∈ s.erase j, (X - C (v i))).coeff k| ≤ 2 ^ N := by
      have := isoFldP_abs_coeff_prod_le (s.erase j) v (fun i hi ↦ by
        have h := hv01 i (Finset.mem_of_mem_erase hi)
        rw [abs_of_nonneg h.1]
        exact h.2) k
      rwa [hcard j hj] at this
    have h2 : |∏ i ∈ s.erase j, (v j - v i)⁻¹| =
        (N : ℝ) ^ N / ((j ! : ℝ) * ((N - j)! : ℝ)) := by
      rw [Finset.abs_prod]
      simp_rw [abs_inv]
      rw [Finset.prod_inv_distrib]
      have hfac : ∀ i ∈ s.erase j, |v j - v i| = |(j : ℝ) - i| / (N : ℝ) := by
        intro i _
        simp only [hv, ← sub_div, abs_div, Nat.abs_cast]
      rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib, Finset.prod_const, hcard j hj,
        hs, show N + 1 = j + (N - j) + 1 by omega, isoFldP_prod_erase_abs_sub, inv_div]
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hexp : (N : ℝ) ^ N / (N ! : ℝ) ≤ (11 / 4) ^ N := by
    calc (N : ℝ) ^ N / (N ! : ℝ) ≤ Real.exp N :=
          Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg N) N
      _ = Real.exp 1 ^ N := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ (11 / 4) ^ N := by
        gcongr
        linarith [Real.exp_one_lt_d9]
  rw [Lagrange.eq_interpolate hvs hdeg, Lagrange.interpolate_apply, finsetSum_coeff]
  calc |∑ j ∈ s, (C (p.eval (v j)) * Lagrange.basis s v j).coeff k|
      ≤ ∑ j ∈ s, |(C (p.eval (v j)) * Lagrange.basis s v j).coeff k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, M * (2 ^ N * ((N : ℝ) ^ N / ((j ! : ℝ) * ((N - j)! : ℝ)))) := by
        gcongr with j hj
        rw [coeff_C_mul, abs_mul]
        exact mul_le_mul (hM _ (hv01 j hj).1 (hv01 j hj).2) (hbasis j hj) (abs_nonneg _) hM0
    _ = M * (2 ^ N * ((N : ℝ) ^ N / (N ! : ℝ))) * ∑ j ∈ s, (N.choose j : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjN : j ≤ N := Finset.mem_range_succ_iff.mp hj
        have hfac := Nat.choose_mul_factorial_mul_factorial hjN
        have hc : (N.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjN).ne'
        have hfac' : (N.choose j : ℝ) * (j ! : ℝ) * ((N - j)! : ℝ) = (N ! : ℝ) := by
          exact_mod_cast hfac
        rw [← hfac']
        field_simp
    _ = M * (2 ^ N * ((N : ℝ) ^ N / (N ! : ℝ))) * 2 ^ N := by
        rw [hs]
        exact_mod_cast congrArg (fun n : ℕ ↦ M * (2 ^ N * ((N : ℝ) ^ N / (N ! : ℝ))) * (n : ℝ))
          (Nat.sum_range_choose N)
    _ ≤ M * (2 ^ N * (11 / 4) ^ N) * 2 ^ N := by gcongr
    _ = M * 11 ^ N := by
        rw [mul_assoc, ← mul_pow, ← mul_pow]
        norm_num

end Ising3D
