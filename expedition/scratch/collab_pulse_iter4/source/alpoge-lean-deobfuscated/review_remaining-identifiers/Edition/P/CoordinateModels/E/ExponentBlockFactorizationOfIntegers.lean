/- Reading edition
Splits a natural number into coprime blocks grouped by prime exponent level, proves each
block power divides it, and bounds the logarithm minus the radical's logarithm by weighted
block logarithms.
-/

module

public import P.Auxiliary.S.SignTableDiagonalApproxHardness

@[expose] public section

open UniqueFactorizationMonoid

namespace AuxiliaryTheory.CoordinateModels.PrimeFactorGroups
variable {r m : ℕ}

def weightLevelSet (r v : ℕ) : Fin (r ^ 2 + 1) := if h : v ≤ r ^ 2 then ⟨v, Nat.lt_succ_of_le h⟩ else 0
def innerExponent (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r
def ex (r : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ := if j = 0 then r else j
def coordinateSubmodule (r m : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ :=
  ∏ l ∈ m.primeFactors with weightLevelSet r (m.factorization l) = j, l ^ innerExponent r (m.factorization l)

theorem ex_bounds (hr : 1 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j ∧ ex r j ≤ r ^ 2 := by
  unfold ex; split_ifs with h
  · exact ⟨hr, Nat.le_self_pow two_ne_zero r⟩
  · exact ⟨Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 h), Nat.lt_succ_iff.1 j.2⟩
private theorem ex_and_multiplier_of_small {v : ℕ} (hWitness : 0 < v) (h : v ≤ r ^ 2) :
    ex r (weightLevelSet r v) = v ∧ innerExponent r v = 1 := by
  simp [ex, weightLevelSet, innerExponent, h, Fin.ext_iff, hWitness.ne']
private theorem ex_and_multiplier_of_large {v : ℕ} (h : r ^ 2 < v) : ex r (weightLevelSet r v) = r ∧ innerExponent r v = v / r := by
  simp [ex, weightLevelSet, innerExponent, Nat.not_le.2 h]
private theorem ex_mul_multiplier_le {v : ℕ} (hWitness : 0 < v) : ex r (weightLevelSet r v) * innerExponent r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · simp [ex_and_multiplier_of_small hWitness h]
  · rw [(ex_and_multiplier_of_large h).1, (ex_and_multiplier_of_large h).2]; exact Nat.mul_div_le v r
private theorem excess_multiplicity_lower_bound (hr : 1 ≤ r) {v : ℕ} (hWitness : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (weightLevelSet r v) : ℝ) - 1) * innerExponent r v := by
  have hx : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hx0 : (r : ℝ) ≠ 0 := (zero_lt_one.trans_le hx).ne'
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(ex_and_multiplier_of_small hWitness h).1, (ex_and_multiplier_of_small hWitness h).2]
    have : (0 : ℝ) ≤ 2 / r * v := by positivity
    push_cast; linarith
  · rw [(ex_and_multiplier_of_large h).1, (ex_and_multiplier_of_large h).2]
    have a : ((v + 1 : ℕ) : ℝ) ≤ (r * (v / r) + r : ℕ) := by
      exact_mod_cast Nat.lt_mul_div_succ v (by omega : 0 < r)
    have b : (r : ℝ) * (2 / r * v) = 2 * v := by field_simp
    have c : ((r ^ 2 : ℕ) : ℝ) < v := by exact_mod_cast h
    push_cast at a c
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < r)
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (by linarith : (0 : ℝ) ≤ r * (v / r : ℕ) + r - v - 1)]
theorem factor_group_pos (j : Fin (r ^ 2 + 1)) : 0 < coordinateSubmodule r m j :=
  Finset.prod_pos fun l hl => pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _
private theorem factorization_pos_of_mem_primes {l : ℕ} (hl : l ∈ m.primeFactors) : 0 < m.factorization l :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hl)
theorem factor_group_pow_dvd (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : coordinateSubmodule r m j ^ ex r j ∣ m := by
  rw [coordinateSubmodule, ← Finset.prod_pow]
  conv_rhs => rw [← Nat.factorization_prod_pow_eq_self hm]
  refine (Finset.prod_dvd_prod_of_dvd _ _ fun l hl => ?_).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hl
  rw [← pow_mul]
  exact pow_dvd_pow l ((mul_comm _ _).trans_le (ex_mul_multiplier_le (factorization_pos_of_mem_primes h1)))
theorem factor_group_dvd (hr : 1 ≤ r) (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : coordinateSubmodule r m j ∣ m :=
  (dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (ex_bounds hr j).1)).trans (factor_group_pow_dvd hm j)
theorem factor_groups_coprime {j j' : Fin (r ^ 2 + 1)} (h : j ≠ j') :
    Nat.Coprime (coordinateSubmodule r m j) (coordinateSubmodule r m j') := by
  refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.prod_right fun l' hl' => ?_
  obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hl
  obtain ⟨h2, rfl⟩ := Finset.mem_filter.1 hl'
  refine Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors h1)
    (Nat.prime_of_mem_primeFactors h2)).2 ?_)
  rintro rfl; exact h rfl
private theorem sum_log_groups_eq_sum_primes (g : Fin (r ^ 2 + 1) → ℝ) : ∑ j, Real.log (coordinateSubmodule r m j) * g j =
    ∑ l ∈ m.primeFactors,
      g (weightLevelSet r (m.factorization l)) * innerExponent r (m.factorization l) * Real.log l := by
  rw [← Finset.sum_fiberwise m.primeFactors fun l => weightLevelSet r (m.factorization l)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coordinateSubmodule, Nat.cast_prod, Real.log_prod, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hl
    rw [Nat.cast_pow, Real.log_pow]; ring
  · exact fun l hl => Nat.cast_ne_zero.2 (pow_ne_zero _
      (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1).ne')
private theorem log_eq_sum_prime_multiplicities (m : ℕ) :
    Real.log m = ∑ l ∈ m.primeFactors, m.factorization l * Real.log l :=
  Real.log_nat_eq_sum_factorization m
private theorem log_radical_eq_sum_log_primes (m : ℕ) :
    Real.log (radical m : ℕ) = ∑ l ∈ m.primeFactors, Real.log l := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod, Real.log_prod]
  exact fun p hp => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hp).ne'
theorem sum_log_groups_mul_ex_le : ∑ j, Real.log (coordinateSubmodule r m j) * ex r j ≤ Real.log m := by
  rw [sum_log_groups_eq_sum_primes, log_eq_sum_prime_multiplicities]
  exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right
    (by exact_mod_cast ex_mul_multiplier_le (factorization_pos_of_mem_primes hl)) (Real.log_natCast_nonneg l)
theorem log_radical_gap_le_weighted_sum (hr : 1 ≤ r) : Real.log m - Real.log (radical m : ℕ) - 2 / r * Real.log m ≤
    ∑ j, Real.log (coordinateSubmodule r m j) * ((ex r j : ℝ) - 1) := by
  rw [sum_log_groups_eq_sum_primes, log_radical_eq_sum_log_primes, log_eq_sum_prime_multiplicities, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun l hl => ?_
  linarith [mul_le_mul_of_nonneg_right (excess_multiplicity_lower_bound hr (factorization_pos_of_mem_primes hl))
    (Real.log_natCast_nonneg l)]
theorem log_radical_mul_of_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    Real.log (radical (m * n) : ℕ) = Real.log (radical m : ℕ) + Real.log (radical n : ℕ) := by
  rw [radical_mul (Nat.coprime_iff_isRelPrime.1 h), Nat.cast_mul, Real.log_mul (by simp) (by simp)]
end AuxiliaryTheory.CoordinateModels.PrimeFactorGroups
