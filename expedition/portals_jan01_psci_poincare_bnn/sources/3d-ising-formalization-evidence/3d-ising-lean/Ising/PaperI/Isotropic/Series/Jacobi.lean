import Ising.Shared.Theta.Products.JtpModTwoMain
import Ising.Shared.Theta.Series.Prod

/-!
# The two-variable Jacobi triple product and Jacobi's identity over `ℤ` (audit EP1)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:eta`, l.2912-2921. The
manuscript quotes the Jacobi triple product in the form of DLMF (17.8.1),

`Σ_{k ∈ ℤ} (-Z)^k q^{k(k-1)/2} = ∏_{n ≥ 1} (1 - qⁿ)(1 - Z q^{n-1})(1 - Z⁻¹ qⁿ)`,

and differentiates it with respect to `Z` at `Z = 1` to obtain Jacobi's identity
`E(q)³ = Σ_{j ≥ 0} (-1)^j (2j + 1) q^{j(j+1)/2}`.

Formal meaning. Both sides of the triple product are power series in `q` whose coefficients are
Laurent polynomials in `Z`: the coefficient of `q^N` on the left is the finite sum of `(-Z)^k`
over the integers `k` with `k(k-1)/2 = N` (all of them lie in `[-N, N+1]`,
`combQX_jtp_solution_mem_Icc`), and the factor of index `n ≥ 2` on the right is `≡ 1` modulo
`q^{n-1}`, so the coefficient of `q^N` of the infinite product is that of the product over
`n ≤ M` for every `M > N`.

Everything in this file is proved (the cited DLMF identity included):

* `combQX_jtp_finite`: the finite two-variable triple product
  `∏_{i<M} (1 - z qⁱ) ∏_{i<N} (1 - z' q^{i+1}) = Σ_j (-1)^{j+N} z^{[j-N]} q^{c(j-N)} [M+N, j]_q`
  (`z z' = 1`, `c(k) = k(k-1)/2`), by induction on `N` from Rothe's identity
  `jtpModTwo_rothe` and the Pascal rule, as `jtpModTwo_finite`;
* `combQX_jtp_two_var`: the triple product for any commutative ring `S` and `z z' = 1`
  (`z = Z`, `z' = Z⁻¹`), coefficientwise (`[2M, j]_q (q; q)_M ≡ 1` modulo the relevant power
  of `q`, `jtpModTwo_gauss_mul_poch_dvd_of_le`);
* `combQX_jtp_laurent`: the literal form of DLMF (17.8.1) over `ℤ[Z, Z⁻¹]`
  (`LaurentPolynomial ℤ`);
* `combQX_jacobi_cube`: Jacobi's identity over `ℤ` for `E = modTwoEtaInt = ∏ (1 - qⁿ)`, by
  the manuscript's differentiation at `Z = 1`: the triple product is applied in the dual
  numbers `ℤ[ε]` with `Z = 1 + ε`, `Z⁻¹ = 1 - ε`; the factor `1 - Z = -ε` kills the
  `ε`-parts of the other factors, and the `ε`-components of the two sides are `-E(q)³` and
  `Σ_k (-1)^k k q^{k(k-1)/2} = -Σ_j (-1)^j (2j + 1) q^{j(j+1)/2}`.

Both main statements were also checked exactly in `scratchQX/jtp_check.py`.
-/

set_option autoImplicit false

open Finset PowerSeries

namespace Ising3D

/-- Every integer `k` with `k(k-1)/2 = N` lies in `[-N, N+1]` (in fact `k = j + 1` or `k = -j`
with `j(j+1)/2 = N`), so the finite sums below run over all integer solutions. -/
theorem combQX_jtp_solution_mem_Icc (N : ℕ) (k : ℤ) (hk : k * (k - 1) = 2 * (N : ℤ)) :
    k ∈ Icc (-(N : ℤ)) ((N : ℤ) + 1) := by
  rw [mem_Icc]
  constructor
  · by_contra h
    push Not at h
    nlinarith
  · by_contra h
    push Not at h
    nlinarith

/-- `Z^k` for an integer `k`, given `z = Z` and `z' = Z⁻¹`. -/
def combQX_zpow {S : Type*} [CommRing S] (z z' : S) (k : ℤ) : S :=
  if 0 ≤ k then z ^ k.toNat else z' ^ (-k).toNat

/-- The exponent `k(k-1)/2` as a natural number. -/
def combQX_tri (k : ℤ) : ℕ := (k * (k - 1) / 2).toNat

/-- `2 · k(k-1)/2 = k(k-1)`. -/
theorem combQX_tri_spec (k : ℤ) : 2 * (combQX_tri k : ℤ) = k * (k - 1) := by
  have he : Even (k * (k - 1)) := Int.even_mul_pred_self k
  have h0 : 0 ≤ k * (k - 1) := by
    rcases le_or_gt k 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  obtain ⟨m, hm⟩ := he
  rw [combQX_tri, Int.toNat_of_nonneg (by omega)]
  omega

/-- `Z^k · Z⁻¹ = Z^{k-1}`. -/
theorem combQX_zpow_mul {S : Type*} [CommRing S] (z z' : S) (hz : z * z' = 1) (k : ℤ) :
    combQX_zpow z z' k * z' = combQX_zpow z z' (k - 1) := by
  unfold combQX_zpow
  rcases lt_trichotomy k 0 with h | rfl | h
  · have ha : ¬ 0 ≤ k := by omega
    have hb : ¬ 0 ≤ k - 1 := by omega
    simp only [ha, hb, ↓reduceIte]
    rw [← pow_succ]
    congr 1
    omega
  · simp
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨(k - 1).toNat, by omega⟩
    have ha : 0 ≤ (n : ℤ) + 1 := by omega
    have hb : 0 ≤ (n : ℤ) + 1 - 1 := by omega
    simp only [ha, hb, ↓reduceIte]
    have h1 : ((n : ℤ) + 1).toNat = n + 1 := by omega
    have h2 : ((n : ℤ) + 1 - 1).toNat = n := by omega
    rw [h1, h2, pow_succ, mul_assoc, hz, mul_one]

/-- The exponent relation `c(k) + N + 1 = c(k - 1) + j` at `k = j - N`. -/
theorem combQX_tri_shift (N j : ℕ) :
    combQX_tri ((j : ℤ) - N) + (N + 1) = combQX_tri ((j : ℤ) - (N + 1 : ℕ)) + j := by
  have h1 := combQX_tri_spec ((j : ℤ) - N)
  have h2 := combQX_tri_spec ((j : ℤ) - (N + 1 : ℕ))
  have h3 : 2 * ((combQX_tri ((j : ℤ) - N) : ℤ) + (N + 1)) =
      2 * ((combQX_tri ((j : ℤ) - (N + 1 : ℕ)) : ℤ) + j) := by
    push_cast at h2 ⊢
    linear_combination h1 - h2
  omega

/-- **Finite Jacobi triple product, two-variable form.** For `q, z, z'` in a commutative ring
with `z z' = 1` (`z' = z⁻¹`),
`∏_{i<M} (1 - z qⁱ) · ∏_{i<N} (1 - z⁻¹ q^{i+1})
  = Σ_{j ≤ M+N} (-1)^{j+N} z^{j-N} q^{(j-N)(j-N-1)/2} [M + N, j]_q`. -/
theorem combQX_jtp_finite {S : Type*} [CommRing S] (q z z' : S) (hz : z * z' = 1) (M N : ℕ) :
    (∏ i ∈ range M, (1 - z * q ^ i)) * ∏ i ∈ range N, (1 - z' * q ^ (i + 1)) =
      ∑ j ∈ range (M + N + 1), (-1) ^ (j + N) * combQX_zpow z z' ((j : ℤ) - N) *
        q ^ combQX_tri ((j : ℤ) - N) * jtpModTwoGauss q (M + N) j := by
  induction N with
  | zero =>
    rw [range_zero, prod_empty, mul_one, jtpModTwo_rothe]
    refine sum_congr rfl fun j _ ↦ ?_
    have h1 : combQX_tri ((j : ℤ) - (0 : ℕ)) = j.choose 2 := by
      have h := combQX_tri_spec ((j : ℤ) - (0 : ℕ))
      have h2 : 2 * (j.choose 2 : ℤ) + j = (j : ℤ) ^ 2 := by
        exact_mod_cast jtpModTwo_two_mul_choose_two j
      have h3 : 2 * (combQX_tri ((j : ℤ) - (0 : ℕ)) : ℤ) = 2 * (j.choose 2 : ℤ) := by
        push_cast at h ⊢
        linear_combination h - h2
      omega
    have h2 : combQX_zpow z z' ((j : ℤ) - (0 : ℕ)) = z ^ j := by
      unfold combQX_zpow
      have ha : 0 ≤ (j : ℤ) - (0 : ℕ) := by omega
      simp only [ha, ↓reduceIte]
      congr 1
    rw [h1, h2, add_zero, add_zero]
    ring
  | succ N ih =>
    rw [prod_range_succ, ← mul_assoc, ih]
    refine jtpModTwo_sum_step _
      (fun j ↦ (-1) ^ (j + N + 1) * combQX_zpow z z' ((j : ℤ) - (N + 1 : ℕ)) *
        q ^ combQX_tri ((j : ℤ) - (N + 1 : ℕ)) * q ^ j * jtpModTwoGauss q (M + N) j)
      _ _ (M + N) ?_ ?_ ?_ ?_
    · intro j
      have hq : q ^ combQX_tri ((j : ℤ) - N) * q ^ (N + 1) =
          q ^ combQX_tri ((j : ℤ) - (N + 1 : ℕ)) * q ^ j := by
        rw [← pow_add, ← pow_add, combQX_tri_shift]
      have hzz : combQX_zpow z z' ((j : ℤ) - N) * z' =
          combQX_zpow z z' ((j : ℤ) - (N + 1 : ℕ)) := by
        rw [combQX_zpow_mul z z' hz]
        congr 1
        push_cast
        ring
      linear_combination
        (-(-1) ^ (j + N) * combQX_zpow z z' ((j : ℤ) - N) * z' *
          jtpModTwoGauss q (M + N) j) * hq +
        (-(-1) ^ (j + N) * q ^ combQX_tri ((j : ℤ) - (N + 1 : ℕ)) * q ^ j *
          jtpModTwoGauss q (M + N) j) * hzz
    · intro j
      have hc : ((j + 1 : ℕ) : ℤ) - (N + 1 : ℕ) = (j : ℤ) - N := by
        push_cast
        ring
      rw [hc, show M + (N + 1) = M + N + 1 from rfl, jtpModTwoGauss_succ_succ]
      ring
    · simp
    · rw [jtpModTwoGauss_of_lt _ _ _ (Nat.lt_succ_self _), mul_zero]

/-- If `k(k-1)/2 ≤ N` then `-N ≤ k ≤ N + 1`. -/
theorem combQX_tri_le_bound (k : ℤ) (N : ℕ) (h : combQX_tri k ≤ N) :
    -(N : ℤ) ≤ k ∧ k ≤ N + 1 := by
  have h1 := combQX_tri_spec k
  have h2 : k * (k - 1) ≤ 2 * N := by
    rw [← h1]
    have : (combQX_tri k : ℤ) ≤ N := by exact_mod_cast h
    omega
  constructor
  · by_contra hc
    push Not at hc
    nlinarith
  · by_contra hc
    push Not at hc
    nlinarith

/-- `k - k(k-1)/2 ≤ 1` and `-k - k(k-1)/2 ≤ 0` for every integer `k`. -/
theorem combQX_tri_ineq (k : ℤ) :
    k - (combQX_tri k : ℤ) ≤ 1 ∧ -k - (combQX_tri k : ℤ) ≤ 0 := by
  have h1 := combQX_tri_spec k
  constructor
  · rcases le_or_gt k 1 with h | h
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : k - 1 ≤ 0)
        (by linarith : k - 2 ≤ 0)]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ k - 1) (by linarith : 0 ≤ k - 2)]
  · rcases le_or_gt k (-1) with h | h
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : k ≤ 0)
        (by linarith : k + 1 ≤ 0)]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ k) (by linarith : 0 ≤ k + 1)]

/-- The coefficient of `q^N` in the term of index `j = M + k` of the finite triple product
multiplied by `(q; q)_M`, for `N < M`: it is `1` if `k(k-1)/2 = N` and `0` otherwise. -/
theorem combQX_jtp_coeff_term {S : Type*} [CommRing S] (N M j : ℕ) (hNM : N < M)
    (hj : j ≤ M + M) :
    coeff N ((X : S⟦X⟧) ^ combQX_tri ((j : ℤ) - M) *
        (jtpModTwoGauss (X : S⟦X⟧) (M + M) j * jtpModTwoPoch X M)) =
      if combQX_tri ((j : ℤ) - M) = N then 1 else 0 := by
  have hd : (X : S⟦X⟧) ^ (N + 1) ∣ X ^ combQX_tri ((j : ℤ) - M) *
      (jtpModTwoGauss (X : S⟦X⟧) (M + M) j * jtpModTwoPoch X M - 1) := by
    rcases Nat.lt_or_ge N (combQX_tri ((j : ℤ) - M)) with h | h
    · exact Dvd.dvd.mul_right (pow_dvd_pow X (by omega)) _
    · obtain ⟨hk1, hk2⟩ := combQX_tri_ineq ((j : ℤ) - M)
      have h1 := jtpModTwo_gauss_mul_poch_dvd_of_le (X : S⟦X⟧) (M + M) j M
        (N + 1 - combQX_tri ((j : ℤ) - M)) hj (by omega) (by omega) (by omega)
      have h2 : (X : S⟦X⟧) ^ (N + 1) = X ^ combQX_tri ((j : ℤ) - M) *
          X ^ (N + 1 - combQX_tri ((j : ℤ) - M)) := by
        rw [← pow_add]
        congr 1
        omega
      rw [h2]
      exact mul_dvd_mul_left _ h1
  have h0 := X_pow_dvd_iff.1 hd N (by omega)
  rw [mul_sub, mul_one, map_sub, sub_eq_zero] at h0
  rw [h0, coeff_X_pow]
  simp only [eq_comm]

/-- **Jacobi triple product, two-variable form** (EP1, l.2912-2915, DLMF (17.8.1)), over any
commutative ring `S` with `z z' = 1` (`z = Z`, `z' = Z⁻¹`), coefficientwise: for `N < M` the
coefficient of `q^N` in `∏_{n=1}^{M} (1 - qⁿ)(1 - Z q^{n-1})(1 - Z⁻¹ qⁿ)` is the sum of
`(-Z)^k` over the integers `k` with `k(k-1)/2 = N`. -/
theorem combQX_jtp_two_var {S : Type*} [CommRing S] (z z' : S) (hz : z * z' = 1) (N M : ℕ)
    (hNM : N < M) :
    coeff N (∏ n ∈ range M, ((1 - (X : S⟦X⟧) ^ (n + 1)) * (1 - C z * X ^ n) *
        (1 - C z' * X ^ (n + 1)))) =
      ∑ k ∈ (Icc (-(N : ℤ)) ((N : ℤ) + 1)).filter (fun k : ℤ ↦ k * (k - 1) = 2 * (N : ℤ)),
        (-1) ^ k.natAbs * (if 0 ≤ k then z ^ k.toNat else z' ^ (-k).toNat) := by
  have hsplit : ∏ n ∈ range M, ((1 - (X : S⟦X⟧) ^ (n + 1)) * (1 - C z * X ^ n) *
      (1 - C z' * X ^ (n + 1))) = jtpModTwoPoch X M *
        ((∏ i ∈ range M, (1 - C z * X ^ i)) * ∏ i ∈ range M, (1 - C z' * X ^ (i + 1))) := by
    rw [jtpModTwoPoch, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun n _ ↦ by ring
  have hzz : (C z : S⟦X⟧) * C z' = 1 := by rw [← map_mul, hz, map_one]
  rw [hsplit, combQX_jtp_finite X (C z) (C z') hzz M M, mul_sum, map_sum]
  have hterm : ∀ j ∈ range (M + M + 1),
      coeff N (jtpModTwoPoch (X : S⟦X⟧) M * ((-1) ^ (j + M) *
        combQX_zpow (C z : S⟦X⟧) (C z') ((j : ℤ) - M) * X ^ combQX_tri ((j : ℤ) - M) *
          jtpModTwoGauss X (M + M) j)) =
        if combQX_tri ((j : ℤ) - M) = N then (-1) ^ (j + M) * combQX_zpow z z' ((j : ℤ) - M)
        else 0 := by
    intro j hj
    have hC : combQX_zpow (C z : S⟦X⟧) (C z') ((j : ℤ) - M) =
        C (combQX_zpow z z' ((j : ℤ) - M)) := by
      unfold combQX_zpow
      split_ifs <;> rw [map_pow]
    have e1 : jtpModTwoPoch (X : S⟦X⟧) M * ((-1) ^ (j + M) *
        combQX_zpow (C z : S⟦X⟧) (C z') ((j : ℤ) - M) * X ^ combQX_tri ((j : ℤ) - M) *
          jtpModTwoGauss X (M + M) j) =
        C ((-1) ^ (j + M) * combQX_zpow z z' ((j : ℤ) - M)) *
          (X ^ combQX_tri ((j : ℤ) - M) *
            (jtpModTwoGauss (X : S⟦X⟧) (M + M) j * jtpModTwoPoch X M)) := by
      rw [hC, map_mul, map_pow, map_neg, map_one]
      ring
    rw [e1, coeff_C_mul,
      combQX_jtp_coeff_term N M j hNM (by have := mem_range.1 hj; omega)]
    split_ifs <;> simp
  rw [sum_congr rfl hterm, ← sum_filter]
  refine sum_nbij' (fun j ↦ (j : ℤ) - M) (fun k ↦ (k + M).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨-, hj2⟩ := mem_filter.1 hj
    have hs := combQX_tri_spec ((j : ℤ) - M)
    obtain ⟨hb1, hb2⟩ := combQX_tri_le_bound ((j : ℤ) - M) N (by omega)
    refine mem_filter.2 ⟨mem_Icc.2 ⟨hb1, hb2⟩, ?_⟩
    rw [← hs, hj2]
  · intro k hk
    obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
    obtain ⟨hk3, hk4⟩ := mem_Icc.1 hk1
    refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
    have hcast : (((k + M).toNat : ℕ) : ℤ) - M = k := by omega
    rw [hcast]
    have hs := combQX_tri_spec k
    have h3 : (2 : ℤ) * combQX_tri k = 2 * N := hs.trans hk2
    omega
  · intro j _
    simp
  · intro k hk
    obtain ⟨hk3, -⟩ := mem_Icc.1 (mem_filter.1 hk).1
    show (((k + M).toNat : ℕ) : ℤ) - M = k
    omega
  · intro j _
    show (-1) ^ (j + M) * combQX_zpow z z' ((j : ℤ) - M) =
      (-1) ^ ((j : ℤ) - M).natAbs * combQX_zpow z z' ((j : ℤ) - M)
    rw [neg_one_pow_eq_pow_mod_two (j + M), neg_one_pow_eq_pow_mod_two ((j : ℤ) - M).natAbs]
    congr 2
    omega

/-- **Jacobi triple product in the form of DLMF (17.8.1)** (EP1, l.2912-2915), over the Laurent
polynomials `ℤ[Z, Z⁻¹]`: for `N < M` the coefficient of `q^N` in
`∏_{n=1}^{M} (1 - qⁿ)(1 - Z q^{n-1})(1 - Z⁻¹ qⁿ)` is `Σ (-1)^k Z^k` over the integers `k` with
`k(k-1)/2 = N`. (Proved from `combQX_jtp_two_var`.) -/
theorem combQX_jtp_laurent (N M : ℕ) (hNM : N < M) :
    coeff N (∏ n ∈ range M, ((1 - (X : (LaurentPolynomial ℤ)⟦X⟧) ^ (n + 1)) *
        (1 - C (LaurentPolynomial.T 1) * X ^ n) *
        (1 - C (LaurentPolynomial.T (-1)) * X ^ (n + 1)))) =
      ∑ k ∈ (Icc (-(N : ℤ)) ((N : ℤ) + 1)).filter (fun k : ℤ ↦ k * (k - 1) = 2 * (N : ℤ)),
        (-1) ^ k.natAbs * (LaurentPolynomial.T k : LaurentPolynomial ℤ) := by
  have hz : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]
    exact LaurentPolynomial.T_zero
  rw [combQX_jtp_two_var _ _ hz N M hNM]
  refine sum_congr rfl fun k _ ↦ ?_
  congr 1
  split_ifs with hk
  · rw [LaurentPolynomial.T_pow, mul_one, Int.toNat_of_nonneg hk]
  · rw [LaurentPolynomial.T_pow, Int.toNat_of_nonneg (by omega)]
    congr 1
    ring

section Cube

open DualNumber

/-- `(1 + ε)^n = 1 + n ε` in the dual numbers. -/
theorem combQX_dual_pow_add (n : ℕ) :
    (1 + ε : DualNumber ℤ) ^ n = 1 + (n : DualNumber ℤ) * ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination (n : DualNumber ℤ) * (DualNumber.eps_mul_eps : (ε * ε : DualNumber ℤ) = 0)

/-- `(1 - ε)^n = 1 - n ε` in the dual numbers. -/
theorem combQX_dual_pow_sub (n : ℕ) :
    (1 - ε : DualNumber ℤ) ^ n = 1 - (n : DualNumber ℤ) * ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination (n : DualNumber ℤ) * (DualNumber.eps_mul_eps : (ε * ε : DualNumber ℤ) = 0)

/-- `Z^k = 1 + k ε` at `Z = 1 + ε`, `Z⁻¹ = 1 - ε`, for every integer `k`. -/
theorem combQX_dual_zpow (k : ℤ) :
    combQX_zpow (1 + ε : DualNumber ℤ) (1 - ε) k = 1 + (k : DualNumber ℤ) * ε := by
  unfold combQX_zpow
  split_ifs with hk
  · rw [combQX_dual_pow_add]
    have h : ((k.toNat : ℕ) : DualNumber ℤ) = (k : DualNumber ℤ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hk]
    rw [h]
  · rw [combQX_dual_pow_sub]
    have h : (((-k).toNat : ℕ) : DualNumber ℤ) = -(k : DualNumber ℤ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
    rw [h]
    ring

/-- `E(q)³ ≡ (q; q)_N (q; q)_{N+1}²` modulo `q^{N+1}` over `ℤ`. -/
theorem combQX_eta_cube_coeff (N : ℕ) :
    coeff N (modTwoEtaInt ^ 3) =
      coeff N (jtpModTwoPoch (X : ℤ⟦X⟧) N * jtpModTwoPoch X (N + 1) ^ 2) := by
  have h1 : (X : ℤ⟦X⟧) ^ (N + 1) ∣ modTwoEtaInt - jtpModTwoPoch X N := by
    have h := jtpModTwo_X_pow_dvd_prod_sub (R := ℤ) (fun _ ↦ 1) N
    simp only [pow_one] at h
    exact h
  have h2 : (X : ℤ⟦X⟧) ^ (N + 1) ∣ modTwoEtaInt - jtpModTwoPoch X (N + 1) := by
    have h := jtpModTwo_X_pow_dvd_prod_sub (R := ℤ) (fun _ ↦ 1) (N + 1)
    simp only [pow_one] at h
    exact (pow_dvd_pow X (by omega)).trans h
  have h3 : (X : ℤ⟦X⟧) ^ (N + 1) ∣
      modTwoEtaInt ^ 3 - jtpModTwoPoch X N * jtpModTwoPoch X (N + 1) ^ 2 := by
    have e : modTwoEtaInt ^ 3 - jtpModTwoPoch (X : ℤ⟦X⟧) N * jtpModTwoPoch X (N + 1) ^ 2 =
        (modTwoEtaInt - jtpModTwoPoch X N) * modTwoEtaInt ^ 2 +
          (modTwoEtaInt - jtpModTwoPoch X (N + 1)) *
            (jtpModTwoPoch X N * (modTwoEtaInt + jtpModTwoPoch X (N + 1))) := by ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right h1 _) (Dvd.dvd.mul_right h2 _)
  have h0 := X_pow_dvd_iff.1 h3 N (by omega)
  rw [map_sub, sub_eq_zero] at h0
  exact h0

/-- The signed sum over the integer solutions of `k(k-1) = 2N`, in terms of the natural
solutions of `j(j+1) = 2N` (`k = j + 1` and `k = -j`). -/
theorem combQX_jacobi_reindex (N : ℕ) :
    ∑ k ∈ (Icc (-(N : ℤ)) ((N : ℤ) + 1)).filter (fun k : ℤ ↦ k * (k - 1) = 2 * (N : ℤ)),
        (-1 : ℤ) ^ k.natAbs * k =
      -∑ j ∈ (range (N + 1)).filter (fun j : ℕ ↦ j * (j + 1) = 2 * N),
        (-1 : ℤ) ^ j * (2 * (j : ℤ) + 1) := by
  rw [← sum_filter_add_sum_filter_not _ (fun k : ℤ ↦ 0 < k)]
  have hpos : ∑ k ∈ ((Icc (-(N : ℤ)) ((N : ℤ) + 1)).filter
      (fun k : ℤ ↦ k * (k - 1) = 2 * (N : ℤ))).filter (fun k : ℤ ↦ 0 < k),
        (-1 : ℤ) ^ k.natAbs * k =
      ∑ j ∈ (range (N + 1)).filter (fun j : ℕ ↦ j * (j + 1) = 2 * N),
        (-1 : ℤ) ^ (j + 1) * ((j : ℤ) + 1) := by
    refine sum_nbij' (fun k ↦ (k - 1).toNat) (fun j ↦ (j : ℤ) + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk1, hk0⟩ := mem_filter.1 hk
      obtain ⟨hk2, hk3⟩ := mem_filter.1 hk1
      obtain ⟨hk4, hk5⟩ := mem_Icc.1 hk2
      have hc : (((k - 1).toNat : ℕ) : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
      refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
      zify
      rw [hc]
      linear_combination hk3
    · intro j hj
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      have hj3 : ((j : ℤ)) * ((j : ℤ) + 1) = 2 * N := by exact_mod_cast hj2
      have hj4 := mem_range.1 hj1
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      linear_combination hj3
    · intro k hk
      obtain ⟨-, hk0⟩ := mem_filter.1 hk
      show (((k - 1).toNat : ℕ) : ℤ) + 1 = k
      omega
    · intro j _
      show (((j : ℤ) + 1 - 1).toNat) = j
      omega
    · intro k hk
      obtain ⟨-, hk0⟩ := mem_filter.1 hk
      have hc : (((k - 1).toNat : ℕ) : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
      have hn : k.natAbs = (k - 1).toNat + 1 := by omega
      rw [hn, hc]
      ring
  have hneg : ∑ k ∈ ((Icc (-(N : ℤ)) ((N : ℤ) + 1)).filter
      (fun k : ℤ ↦ k * (k - 1) = 2 * (N : ℤ))).filter (fun k : ℤ ↦ ¬ 0 < k),
        (-1 : ℤ) ^ k.natAbs * k =
      ∑ j ∈ (range (N + 1)).filter (fun j : ℕ ↦ j * (j + 1) = 2 * N),
        (-1 : ℤ) ^ j * (-(j : ℤ)) := by
    refine sum_nbij' (fun k ↦ (-k).toNat) (fun j ↦ -(j : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk1, hk0⟩ := mem_filter.1 hk
      obtain ⟨hk2, hk3⟩ := mem_filter.1 hk1
      obtain ⟨hk4, hk5⟩ := mem_Icc.1 hk2
      have hc : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
      zify
      rw [hc]
      linear_combination hk3
    · intro j hj
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      have hj3 : ((j : ℤ)) * ((j : ℤ) + 1) = 2 * N := by exact_mod_cast hj2
      have hj4 := mem_range.1 hj1
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      linear_combination hj3
    · intro k hk
      obtain ⟨-, hk0⟩ := mem_filter.1 hk
      show -(((-k).toNat : ℕ) : ℤ) = k
      omega
    · intro j _
      show ((- -(j : ℤ)).toNat) = j
      omega
    · intro k hk
      obtain ⟨-, hk0⟩ := mem_filter.1 hk
      have hc : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have hn : k.natAbs = (-k).toNat := by omega
      rw [hn, hc]
      ring
  rw [hpos, hneg, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ]
  ring

/-- **Jacobi's identity over `ℤ`** (EP1, l.2916-2920):
`E(q)³ = Σ_{j ≥ 0} (-1)^j (2j + 1) q^{j(j+1)/2}` for `E(q) = ∏_{n ≥ 1} (1 - qⁿ)`
(`modTwoEtaInt`); the coefficient of `q^N` is the sum over the (at most one) `j ≤ N` with
`j(j+1)/2 = N`. -/
theorem combQX_jacobi_cube :
    modTwoEtaInt ^ 3 = PowerSeries.mk fun N : ℕ ↦
      ∑ j ∈ (range (N + 1)).filter (fun j : ℕ ↦ j * (j + 1) = 2 * N),
        (-1 : ℤ) ^ j * (2 * (j : ℤ) + 1) := by
  ext N
  rw [coeff_mk]
  have hz : (1 + ε : DualNumber ℤ) * (1 - ε) = 1 := by
    linear_combination (-1 : DualNumber ℤ) *
      (DualNumber.eps_mul_eps : (ε * ε : DualNumber ℤ) = 0)
  have h := combQX_jtp_two_var (1 + ε : DualNumber ℤ) (1 - ε) hz N (N + 1)
    (Nat.lt_succ_self N)
  have hs := congrArg TrivSqZeroExt.snd h
  -- the right-hand side
  have hR : TrivSqZeroExt.snd (∑ k ∈ (Icc (-(N : ℤ)) ((N : ℤ) + 1)).filter
      (fun k : ℤ ↦ k * (k - 1) = 2 * (N : ℤ)), (-1 : DualNumber ℤ) ^ k.natAbs *
        (if 0 ≤ k then (1 + ε : DualNumber ℤ) ^ k.toNat else (1 - ε) ^ (-k).toNat)) =
      ∑ k ∈ (Icc (-(N : ℤ)) ((N : ℤ) + 1)).filter (fun k : ℤ ↦ k * (k - 1) = 2 * (N : ℤ)),
        (-1 : ℤ) ^ k.natAbs * k := by
    rw [TrivSqZeroExt.snd_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have hzp := combQX_dual_zpow k
    unfold combQX_zpow at hzp
    rw [hzp]
    have hc : ((-1 : DualNumber ℤ)) ^ k.natAbs = (((-1 : ℤ) ^ k.natAbs : ℤ) : DualNumber ℤ) := by
      push_cast
      rfl
    rw [hc]
    simp
  -- the left-hand side
  have hL : TrivSqZeroExt.snd (coeff N (∏ n ∈ range (N + 1),
      ((1 - (X : (DualNumber ℤ)⟦X⟧) ^ (n + 1)) * (1 - C (1 + ε : DualNumber ℤ) * X ^ n) *
        (1 - C (1 - ε : DualNumber ℤ) * X ^ (n + 1))))) = -coeff N (modTwoEtaInt ^ 3) := by
    obtain ⟨cz, hcz⟩ : ∃ cz : (DualNumber ℤ)⟦X⟧, cz = C (1 + ε : DualNumber ℤ) := ⟨_, rfl⟩
    obtain ⟨cz', hcz'⟩ : ∃ cz' : (DualNumber ℤ)⟦X⟧, cz' = C (1 - ε : DualNumber ℤ) := ⟨_, rfl⟩
    rw [← hcz, ← hcz']
    set R : (DualNumber ℤ)⟦X⟧ := -((∏ n ∈ range N,
      ((1 - (X : (DualNumber ℤ)⟦X⟧) ^ (n + 1 + 1)) * (1 - cz * X ^ (n + 1)) *
        (1 - cz' * X ^ (n + 1 + 1)))) * ((1 - X) * (1 - cz' * X))) with hR'
    have hP : ∏ n ∈ range (N + 1),
        ((1 - (X : (DualNumber ℤ)⟦X⟧) ^ (n + 1)) * (1 - cz * X ^ n) *
          (1 - cz' * X ^ (n + 1))) = C (ε : DualNumber ℤ) * R := by
      rw [prod_range_succ', hR']
      have h0 : (1 : (DualNumber ℤ)⟦X⟧) - cz * X ^ 0 = -C ε := by
        rw [hcz, pow_zero, mul_one, map_add, map_one]
        ring
      rw [h0, zero_add, pow_one]
      ring
    let φ : DualNumber ℤ →+* ℤ := (TrivSqZeroExt.fstHom ℤ ℤ ℤ : DualNumber ℤ →ₐ[ℤ] ℤ)
    have hφ : ∀ y : DualNumber ℤ, φ y = TrivSqZeroExt.fst y := fun _ ↦ rfl
    have hmap : PowerSeries.map φ R =
        -(jtpModTwoPoch (X : ℤ⟦X⟧) N * jtpModTwoPoch X (N + 1) ^ 2) := by
      have hm1 : PowerSeries.map φ cz = 1 := by
        rw [hcz, PowerSeries.map_C, hφ]
        simp
      have hm2 : PowerSeries.map φ cz' = 1 := by
        rw [hcz', PowerSeries.map_C, hφ]
        simp
      rw [hR', map_neg, map_mul, map_prod]
      simp only [map_mul, map_sub, map_one, map_pow, PowerSeries.map_X, hm1, hm2, one_mul]
      rw [prod_mul_distrib, prod_mul_distrib, jtpModTwoPoch, jtpModTwoPoch, prod_range_succ']
      simp only [zero_add, pow_one]
      ring
    rw [hP, coeff_C_mul]
    have h1 : TrivSqZeroExt.snd ((ε : DualNumber ℤ) * coeff N R) =
        TrivSqZeroExt.fst (coeff N R) := by simp
    rw [h1, ← hφ, ← coeff_map, hmap, map_neg, combQX_eta_cube_coeff]
  rw [hL, hR, combQX_jacobi_reindex] at hs
  exact neg_injective hs

end Cube

end Ising3D
