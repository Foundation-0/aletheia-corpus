import Ising.PaperII.MagneticField.Activity.NegBridge

/-!
# Stage ExAO, second run: coefficient identities for the moment polynomials

Polynomial identities used in the proof of Theorem field:affine-dichotomy of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` (tex 4137-4141).
Everything is universally quantified in the indices; nothing is evaluated.

* `exAO_C_zero`, `exAO_B_zero`: the conventions `C_0 = 0`, `B_0 = 0` of `exAE_C`, `exAE_B`;
* `exAO_C_coeff_two`: "expand `(1-y)^n` by the binomial theorem" (tex 4137), modulo two:
  `[y^r] C_n ≡ Σ_{k ≤ r} [y^k] B_n · binom(n, r-k)`;
* `exAO_odd_shift_coeff`, `exAO_even_shift_coeff`: "for odd `c`, the affine map `y = a + cX` is
  invertible modulo two; the inverse binomial change of polynomial basis is another bounded
  affine sum" (tex 4137);
* `exAO_C_coeff`: `[y^r] C_n = [r = 0] ½ binom(2n, n) + Σ_{m=1}^{r³} binom(2n, n+m) [y^r] q_m`
  ("`[y^r] ρ` is a polynomial in `ζ`", tex 4141: the support law bounds `m` in terms of `r`
  alone);
* `exAO_B_coeff`: "division by `(1-y)^n` through degree `r` uses only the finitely many lower
  `y`-degrees and the coefficients `binom(n+i-1, i)`, `0 ≤ i ≤ r`" (tex 4141);
* `exAO_even_comp_coeff`: "substitution of the even polynomial `a + cX` kills all `r ≥ p`
  modulo `2^p`" (tex 4141);
* `exAO_half_centralBinom`: `½ binom(2n, n) = binom(2n-1, n-1)` for `n ≥ 1`.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

/-- The affine polynomial `a + cX` has degree at most one. -/
theorem exAO_pl_natDegree_affine_le (a c : ℤ) : (C a + C c * X : ℤ[X]).natDegree ≤ 1 := by
  rw [add_comm]
  exact natDegree_linear_le

/-- In `(ℤ/2)[X]`, `1 + 1 = 0`. -/
theorem exAO_pl_one_add_one : (1 + 1 : (ZMod 2)[X]) = 0 :=
  CharTwo.add_self_eq_zero 1

/-- If `a` and `c` are even, then `2^r` divides every coefficient of `(a + cX)^r`. -/
theorem exAO_pl_two_pow_dvd_coeff (a c : ℤ) (ha : Even a) (hc : Even c) (r j : ℕ) :
    (2 : ℤ) ^ r ∣ ((C a + C c * X : ℤ[X]) ^ r).coeff j := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hc
  have h : (C (u + u) + C (v + v) * X : ℤ[X]) = C 2 * (C u + C v * X) := by
    rw [← two_mul, ← two_mul, C_mul, C_mul]
    ring
  rw [h, mul_pow, ← C_pow, coeff_C_mul]
  exact dvd_mul_right _ _

/-- `C_0 = 0` (convention of `exAE_C` at the unused index `0`). -/
theorem exAO_C_zero : exAE_C 0 = 0 := by
  simp [exAE_C]

/-- `B_0 = 0` (convention of `exAE_B` at the unused index `0`). -/
theorem exAO_B_zero : exAE_B 0 = 0 := by
  rw [exAE_B, exAO_C_zero, zero_divByMonic, mul_zero]

/-- `½ binom(2n, n) = binom(2n-1, n-1)` for `n ≥ 1`. -/
theorem exAO_half_centralBinom (n : ℕ) (hn : 1 ≤ n) :
    n.centralBinom / 2 = (2 * n - 1).choose (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : (k + 1).centralBinom = 2 * (2 * k + 1).choose k := by
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
      Nat.choose_succ_succ, Nat.choose_symm_half]
    ring
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [h1, h2, Nat.add_sub_cancel]
  omega

/-- **The binomial expansion of `(1-y)^n` modulo two** (tex 4137): for all `n, r`,
`[y^r] C_n ≡ Σ_{k=0}^{r} [y^k] B_n · binom(n, r-k) (mod 2)`, from `C_n = (1-y)^n B_n`. -/
theorem exAO_C_coeff_two (n r : ℕ) :
    (((exAE_C n).coeff r : ℤ) : ZMod 2) =
      ∑ k ∈ Finset.range (r + 1), (((exAE_B n).coeff k : ℤ) : ZMod 2) *
        (Nat.choose n (r - k) : ZMod 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [exAO_C_zero, exAO_B_zero]
    simp
  · have h2 : (exAE_C n).map (Int.castRingHom (ZMod 2)) =
        (exAE_B n).map (Int.castRingHom (ZMod 2)) * (1 + X) ^ n := by
      have hsub : (1 - X : (ZMod 2)[X]) = 1 + X := by
        rw [sub_eq_add_neg, CharTwo.neg_eq]
      rw [(exAE_height_divisibility n hn).1, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_sub, Polynomial.map_one, map_X, hsub, mul_comm]
    have h3 := congrArg (fun p ↦ p.coeff r) h2
    simp only [coeff_map, eq_intCast] at h3
    rw [h3, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_one_add_X_pow, coeff_map, eq_intCast]

/-- **The inverse binomial change of basis modulo two, odd shift** (tex 4137): if `a` and `c`
are odd and `deg P ≤ D`, then `[y^k] P ≡ Σ_{j ≤ D} [X^j] P(a + cX) · binom(j, k) (mod 2)`
(modulo two `a + cX = 1 + X`, and `P(y) = P(1 + (1 + y))`). -/
theorem exAO_odd_shift_coeff (P : ℤ[X]) (D : ℕ) (hD : P.natDegree ≤ D) (a c : ℤ) (ha : Odd a)
    (hc : Odd c) (k : ℕ) :
    ((P.coeff k : ℤ) : ZMod 2) =
      ∑ j ∈ Finset.range (D + 1), (((P.comp (C a + C c * X)).coeff j : ℤ) : ZMod 2) *
        (Nat.choose j k : ZMod 2) := by
  have ha1 : ((a : ℤ) : ZMod 2) = 1 := ZMod.intCast_eq_one_iff_odd.2 ha
  have hc1 : ((c : ℤ) : ZMod 2) = 1 := ZMod.intCast_eq_one_iff_odd.2 hc
  have hG : (P.comp (C a + C c * X)).map (Int.castRingHom (ZMod 2)) =
      (P.map (Int.castRingHom (ZMod 2))).comp (1 + X) := by
    rw [map_comp, Polynomial.map_add, Polynomial.map_mul, map_C, map_C, map_X, eq_intCast,
      eq_intCast, ha1, hc1, C_1, one_mul]
  have hP : P.map (Int.castRingHom (ZMod 2)) =
      ((P.comp (C a + C c * X)).map (Int.castRingHom (ZMod 2))).comp (X + 1) := by
    rw [hG, comp_assoc, add_comp, one_comp, X_comp, add_comm X 1, ← add_assoc,
      exAO_pl_one_add_one, zero_add, comp_X]
  have hdeg : ((P.comp (C a + C c * X)).map (Int.castRingHom (ZMod 2))).natDegree < D + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_map_le).trans (natDegree_comp_le.trans ?_))
    calc P.natDegree * (C a + C c * X : ℤ[X]).natDegree
        ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ (exAO_pl_natDegree_affine_le a c)
      _ = P.natDegree := mul_one _
      _ ≤ D := hD
  have h : ((P.coeff k : ℤ) : ZMod 2) = (P.map (Int.castRingHom (ZMod 2))).coeff k := by
    rw [coeff_map, eq_intCast]
  rw [h, hP, comp_eq_sum_left, sum_over_range' _ (fun n ↦ by rw [C_0, zero_mul]) (D + 1) hdeg,
    finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_C_mul, coeff_X_add_one_pow, coeff_map, eq_intCast]

/-- **The change of basis modulo two, even shift**: if `a` is even and `c` is odd, then
`[y^k] P ≡ [X^k] P(a + cX) (mod 2)` (modulo two `a + cX = X`). -/
theorem exAO_even_shift_coeff (P : ℤ[X]) (a c : ℤ) (ha : Even a) (hc : Odd c) (k : ℕ) :
    ((P.coeff k : ℤ) : ZMod 2) = (((P.comp (C a + C c * X)).coeff k : ℤ) : ZMod 2) := by
  have ha0 : ((a : ℤ) : ZMod 2) = 0 := ZMod.intCast_eq_zero_iff_even.2 ha
  have hc1 : ((c : ℤ) : ZMod 2) = 1 := ZMod.intCast_eq_one_iff_odd.2 hc
  have hG : (P.comp (C a + C c * X)).map (Int.castRingHom (ZMod 2)) =
      P.map (Int.castRingHom (ZMod 2)) := by
    rw [map_comp, Polynomial.map_add, Polynomial.map_mul, map_C, map_C, map_X, eq_intCast,
      eq_intCast, ha0, hc1, C_0, C_1, one_mul, zero_add, comp_X]
  have h := congrArg (fun p ↦ p.coeff k) hG
  simp only [coeff_map, eq_intCast] at h
  exact h.symm

/-- **`[y^r] C_n` as a fixed finite combination of binomial sequences** (tex 4141). For all
`n, r`: `[y^r] C_n = [r = 0] ½ binom(2n, n) + Σ_{m=1}^{r³} binom(2n, n+m) [y^r] q_m`. The range
of `m` depends on `r` only: `[y^r] q_m = -[y^r ζ^m] ρ` vanishes for `m > r³` by the support
law (`[y^r] ρ` is a polynomial in `ζ`), and `binom(2n, n+m) = 0` for `m > n`. -/
theorem exAO_C_coeff (n r : ℕ) :
    (exAE_C n).coeff r = (if r = 0 then ((n.centralBinom / 2 : ℕ) : ℤ) else 0) +
      ∑ m ∈ Finset.Icc 1 (r ^ 3), (Nat.choose (2 * n) (n + m) : ℤ) * (exAE_q m).coeff r := by
  have h1 : (exAE_C n).coeff r = (if r = 0 then ((n.centralBinom / 2 : ℕ) : ℤ) else 0) +
      ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℤ) * (exAE_q m).coeff r := by
    rw [exAE_C, coeff_add, coeff_C, finsetSum_coeff]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coeff_C_mul]
  have hA : ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℤ) * (exAE_q m).coeff r =
      ∑ m ∈ Finset.Icc 1 (max n (r ^ 3)),
        (Nat.choose (2 * n) (n + m) : ℤ) * (exAE_q m).coeff r := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (le_max_left _ _)) fun m hm hmn ↦ ?_
    rw [Finset.mem_Icc] at hm hmn
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  have hB : ∑ m ∈ Finset.Icc 1 (r ^ 3), (Nat.choose (2 * n) (n + m) : ℤ) * (exAE_q m).coeff r =
      ∑ m ∈ Finset.Icc 1 (max n (r ^ 3)),
        (Nat.choose (2 * n) (n + m) : ℤ) * (exAE_q m).coeff r := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (le_max_right _ _)) fun m hm hmn ↦ ?_
    rw [Finset.mem_Icc] at hm hmn
    have hlt : r ^ 3 < m := by
      rw [not_and, not_le] at hmn
      exact hmn hm.1
    have hsq : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
    have hq := exAO_coeff_rho_q r m
    rw [exAO_coeff_rho_eq_zero r m (Or.inr (Or.inl (by linarith)))] at hq
    rw [neg_eq_zero.1 hq.symm, mul_zero]
  rw [h1, hA, hB]

/-- **Division by `(1-y)^n` through degree `r`** (tex 4141): for `n ≥ 1` and all `r`,
`[y^r] B_n = Σ_{i=0}^{r} binom(n+i-1, i) [y^{r-i}] C_n`. -/
theorem exAO_B_coeff (n r : ℕ) (hn : 1 ≤ n) :
    (exAE_B n).coeff r =
      ∑ i ∈ Finset.range (r + 1), (Nat.choose (n + i - 1) i : ℤ) * (exAE_C n).coeff (r - i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hps : ((exAE_B (d + 1) : ℤ[X]) : PowerSeries ℤ) =
      PowerSeries.mk (fun i ↦ ((Nat.choose (d + i) d : ℕ) : ℤ)) *
        ((exAE_C (d + 1) : ℤ[X]) : PowerSeries ℤ) := by
    rw [(exAE_height_divisibility (d + 1) hn).1, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, ← mul_assoc,
      PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one, one_mul]
  have h := congrArg (PowerSeries.coeff r) hps
  rw [Polynomial.coeff_coe, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : d + 1 + i - 1 = d + i := by omega
  rw [PowerSeries.coeff_mk, Polynomial.coeff_coe, hi, Nat.choose_symm_add]

/-- The coefficients of `(a + cX)^r` of index `j > r` vanish. -/
theorem exAO_affine_pow_coeff_eq_zero (a c : ℤ) (r j : ℕ) (h : r < j) :
    ((C a + C c * X : ℤ[X]) ^ r).coeff j = 0 := by
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ h)
  have h1 := natDegree_pow_le_of_le r (exAO_pl_natDegree_affine_le a c)
  rwa [mul_one] at h1

/-- **Even substitutions kill the degrees `r ≥ p` modulo `2^p`** (tex 4141): if `a` and `c`
are even, then for every integer polynomial `P` and all `p, j`,
`[X^j] P(a + cX) ≡ Σ_{r < p} [y^r] P · [X^j] (a + cX)^r (mod 2^p)`. -/
theorem exAO_even_comp_coeff (P : ℤ[X]) (a c : ℤ) (ha : Even a) (hc : Even c) (p j : ℕ) :
    (((P.comp (C a + C c * X)).coeff j : ℤ) : ZMod (2 ^ p)) =
      ∑ r ∈ Finset.range p, ((P.coeff r : ℤ) : ZMod (2 ^ p)) *
        ((((C a + C c * X : ℤ[X]) ^ r).coeff j : ℤ) : ZMod (2 ^ p)) := by
  have hcomp : P.comp (C a + C c * X) = ∑ r ∈ Finset.range (max p (P.natDegree + 1)),
      C (P.coeff r) * (C a + C c * X) ^ r := by
    rw [comp_eq_sum_left]
    exact sum_over_range' P (fun n ↦ by rw [C_0, zero_mul]) _
      (lt_max_of_lt_right (Nat.lt_succ_self _))
  have hsum : ∑ r ∈ Finset.range p, ((P.coeff r : ℤ) : ZMod (2 ^ p)) *
        ((((C a + C c * X : ℤ[X]) ^ r).coeff j : ℤ) : ZMod (2 ^ p)) =
      ∑ r ∈ Finset.range (max p (P.natDegree + 1)), ((P.coeff r : ℤ) : ZMod (2 ^ p)) *
        ((((C a + C c * X : ℤ[X]) ^ r).coeff j : ℤ) : ZMod (2 ^ p)) := by
    refine Finset.sum_subset (Finset.range_subset_range.2 (le_max_left _ _)) fun r _ hr ↦ ?_
    rw [Finset.mem_range, not_lt] at hr
    have hdvd : ((2 ^ p : ℕ) : ℤ) ∣ ((C a + C c * X : ℤ[X]) ^ r).coeff j := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact (pow_dvd_pow 2 hr).trans (exAO_pl_two_pow_dvd_coeff a c ha hc r j)
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd, mul_zero]
  rw [hsum, hcomp, finsetSum_coeff, Int.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [coeff_C_mul, Int.cast_mul]

end Ising3D
