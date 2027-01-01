import Ising.Shared.Foundations.Prelude

/-!
# Stage ExAA: factorisation of a formal unit as `∏ (1 - A_n X^n)`

Generic algebra behind the product representation `field:global-product` and the triangular
relation `field:product-recursion` / `field:moments` of `cubic_ising_onsager.tex` (tex 697-723,
3948-3953, inventory entry J108, generic part): "Successive extraction of factors `1 - A_n s^n`
therefore yields integer polynomials. Taking formal logarithms gives (field:moments) and
(field:product-recursion)."

For a power series `U` over a commutative ring `R`, `exAA_unitFactor U n` is the coefficient `A_n`
obtained by successive extraction, and `exAA_unitProd U n = ∏_{m=1}^{n} (1 - A_m X^m)` is the
`n`-th partial product.

## Results

* `exAA_unitProd_eq`: the partial products are the products of the extracted factors;
* `exAA_unitFactor_spec`: if `U` has constant coefficient `1`, then
  `U ≡ ∏_{m ≤ n} (1 - A_m X^m)` modulo `X^{n+1}` for every `n` (the infinite product converges
  coefficientwise to `U`);
* `exAA_unitFactor_unique`: uniqueness of the factorisation;
* `exAA_unitFactor_map`, `exAA_unitFactor_mem`: the `A_n` are natural in the ring and lie in
  every subring containing the coefficients of `U` (integrality of the `A_n`);
* `exAA_unitFactor_divisor`: if `X U' = -U · Σ_{n ≥ 1} B_n X^n` (that is `U = exp(-Σ B_n X^n/n)`
  when `R` is a `ℚ`-algebra), then `B_n = Σ_{m ∣ n} m A_m^{n/m}` for `n ≥ 1`;
* `exAA_expNeg`, `exAA_expNeg_constantCoeff`, `exAA_expNeg_derivative`: over a `ℚ`-algebra, the
  series `exp(-Σ_{n ≥ 1} B_n X^n / n)` and its logarithmic derivative;
* `exAA_unitFactor_divisor_exp`: the divisor relation for `U = exp(-Σ B_n X^n/n)`;
* `exAA_unitFactor_recursion`, `exAA_unitFactor_eq_of_recursion`: the triangular relation
  `n A_n = B_n - Σ_{m ∣ n, m < n} m A_m^{n/m}` and the fact that it characterises the `A_n` over
  a `ℚ`-algebra.
-/

set_option autoImplicit false

namespace Ising3D

open PowerSeries

/-- The partial products of the successive extraction: `P_0 = 1` and
`P_{n+1} = P_n · (1 - A_{n+1} X^{n+1})` with `A_{n+1} = [X^{n+1}] P_n - [X^{n+1}] U`, the unique
choice making `P_{n+1} ≡ U` modulo `X^{n+2}` when `U` has constant coefficient `1`. -/
noncomputable def exAA_unitProd {R : Type*} [CommRing R] (U : PowerSeries R) : ℕ → PowerSeries R
  | 0 => 1
  | n + 1 => exAA_unitProd U n *
      (1 - C (coeff (n + 1) (exAA_unitProd U n) - coeff (n + 1) U) * X ^ (n + 1))

/-- The coefficient `A_n` of the factorisation `U = ∏_{n ≥ 1} (1 - A_n X^n)` of a power series with
constant coefficient `1`, by successive extraction (tex 3953); `A_0 = 0` by convention. -/
noncomputable def exAA_unitFactor {R : Type*} [CommRing R] (U : PowerSeries R) : ℕ → R
  | 0 => 0
  | n + 1 => coeff (n + 1) (exAA_unitProd U n) - coeff (n + 1) U

/-- The partial products are the products of the extracted factors:
`P_n = ∏_{m=1}^{n} (1 - A_m X^m)`. -/
theorem exAA_unitProd_eq {R : Type*} [CommRing R] (U : PowerSeries R) (n : ℕ) :
    exAA_unitProd U n = ∏ m ∈ Finset.Icc 1 n, (1 - C (exAA_unitFactor U m) * X ^ m) := by
  induction n with
  | zero => simp [exAA_unitProd]
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← ih]
    rfl

/-- A finite product `∏_{m=1}^{n} (1 - a_m X^m)` has constant coefficient `1`. -/
theorem exAA_uf_constantCoeff_prod {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    constantCoeff (∏ m ∈ Finset.Icc 1 n, (1 - C (a m) * X ^ m)) = 1 := by
  rw [map_prod]
  refine Finset.prod_eq_one fun m hm ↦ ?_
  have hm0 : m ≠ 0 := by
    have := (Finset.mem_Icc.mp hm).1
    omega
  simp [hm0]

/-- Multiplying `P` by `1 - a X^{n+1}` does not change the coefficients of degree `≤ n`. -/
theorem exAA_uf_coeff_mul_factor_le {R : Type*} [CommRing R] (P : PowerSeries R) (a : R)
    (n k : ℕ) (hk : k ≤ n) :
    coeff k (P * (1 - C a * X ^ (n + 1))) = coeff k P := by
  have hlt : ¬ n + 1 ≤ k := by omega
  rw [mul_sub, mul_one, map_sub, ← mul_assoc, coeff_mul_X_pow']
  simp only [hlt, ↓reduceIte, sub_zero]

/-- Multiplying `P` by `1 - a X^{n+1}` changes the coefficient of degree `n + 1` by
`-a · P(0)`. -/
theorem exAA_uf_coeff_mul_factor_succ {R : Type*} [CommRing R] (P : PowerSeries R) (a : R)
    (n : ℕ) :
    coeff (n + 1) (P * (1 - C a * X ^ (n + 1))) = coeff (n + 1) P - a * constantCoeff P := by
  rw [mul_sub, mul_one, map_sub, ← mul_assoc, coeff_mul_X_pow']
  simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_mul_C, coeff_zero_eq_constantCoeff_apply]
  ring

/-- If `U` has constant coefficient `1`, the `n`-th partial product of the successive extraction
agrees with `U` in all coefficients of degree `≤ n`. -/
theorem exAA_uf_coeff_unitProd {R : Type*} [CommRing R] (U : PowerSeries R)
    (hU : constantCoeff U = 1) (n k : ℕ) (hk : k ≤ n) :
    coeff k (exAA_unitProd U n) = coeff k U := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [exAA_unitProd, hU]
  | succ n ih =>
    rcases Nat.lt_or_ge k (n + 1) with hlt | hge
    · rw [exAA_unitProd, exAA_uf_coeff_mul_factor_le _ _ _ _ (by omega), ih k (by omega)]
    · obtain rfl : k = n + 1 := by omega
      have h0 : constantCoeff (exAA_unitProd U n) = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, ih 0 (by omega),
          coeff_zero_eq_constantCoeff_apply, hU]
      rw [exAA_unitProd, exAA_uf_coeff_mul_factor_succ, h0]
      ring

/-- **Existence of the factorisation.** If `U` has constant coefficient `1`, then for every `n`
the product `∏_{m=1}^{n} (1 - A_m X^m)` agrees with `U` in all coefficients of degree `≤ n`. Hence
`U = ∏_{n ≥ 1} (1 - A_n X^n)` coefficientwise (the coefficient of `X^k` in the partial product is
that of `U` as soon as `n ≥ k`). -/
theorem exAA_unitFactor_spec {R : Type*} [CommRing R] (U : PowerSeries R)
    (hU : constantCoeff U = 1) (n k : ℕ) (hk : k ≤ n) :
    coeff k (∏ m ∈ Finset.Icc 1 n, (1 - C (exAA_unitFactor U m) * X ^ m)) = coeff k U := by
  rw [← exAA_unitProd_eq]
  exact exAA_uf_coeff_unitProd U hU n k hk

/-- **Uniqueness of the factorisation.** If a sequence `A'` satisfies
`∏_{m=1}^{n} (1 - A'_m X^m) ≡ U` modulo `X^{n+1}` for every `n`, then `A'_n = A_n` for all
`n ≥ 1`. -/
theorem exAA_unitFactor_unique {R : Type*} [CommRing R] (U : PowerSeries R) (A' : ℕ → R)
    (h : ∀ n k : ℕ, k ≤ n →
      coeff k (∏ m ∈ Finset.Icc 1 n, (1 - C (A' m) * X ^ m)) = coeff k U)
    (n : ℕ) (hn : 1 ≤ n) : A' n = exAA_unitFactor U n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hprod : ∏ m ∈ Finset.Icc 1 n, (1 - C (A' m) * X ^ m) = exAA_unitProd U n := by
      rw [exAA_unitProd_eq]
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      rw [ih m (by omega) hm1]
    have key := h (n + 1) (n + 1) le_rfl
    rw [Finset.prod_Icc_succ_top (by omega), exAA_uf_coeff_mul_factor_succ,
      exAA_uf_constantCoeff_prod, hprod, mul_one] at key
    rw [exAA_unitFactor, ← key]
    ring

/-- The partial products of the successive extraction are natural in the coefficient ring. -/
theorem exAA_uf_unitProd_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (U : PowerSeries R) (n : ℕ) :
    exAA_unitProd (U.map f) n = (exAA_unitProd U n).map f := by
  induction n with
  | zero => simp [exAA_unitProd]
  | succ n ih =>
    rw [exAA_unitProd, exAA_unitProd, ih]
    simp only [map_mul, map_sub, map_one, map_pow, map_C, map_X, coeff_map]

/-- The extracted coefficients are natural in the coefficient ring. -/
theorem exAA_unitFactor_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (U : PowerSeries R) (n : ℕ) :
    exAA_unitFactor (U.map f) n = f (exAA_unitFactor U n) := by
  cases n with
  | zero => simp [exAA_unitFactor]
  | succ n =>
    rw [exAA_unitFactor, exAA_unitFactor, exAA_uf_unitProd_map, coeff_map, coeff_map, map_sub]

/-- **Integrality of the factors.** If all coefficients of `U` lie in a subring `S`, then so do
all `A_n` (tex 3953: an integral unit has integer product polynomials). -/
theorem exAA_unitFactor_mem {R : Type*} [CommRing R] (S : Subring R) (U : PowerSeries R)
    (hU : ∀ k : ℕ, coeff k U ∈ S) (n : ℕ) : exAA_unitFactor U n ∈ S := by
  have hmap : U = (PowerSeries.mk fun k ↦ (⟨coeff k U, hU k⟩ : S)).map S.subtype := by
    ext k
    simp
  rw [hmap, exAA_unitFactor_map]
  exact SetLike.coe_mem _

/-- The logarithmic-derivative series of a single factor `F = 1 - a X^m`, namely
`-X F'/F = Σ_{k ≥ 1} m a^k X^{mk}`: the coefficient of `X^n` is `m a^{n/m}` if `m ∣ n` and
`n ≠ 0`, and `0` otherwise. -/
noncomputable def exAA_uf_factorSeries {R : Type*} [CommRing R] (a : R) (m : ℕ) :
    PowerSeries R :=
  PowerSeries.mk fun n ↦ if m ∈ n.divisors then (m : R) * a ^ (n / m) else 0

/-- Logarithmic derivative of a single factor: for `m ≥ 1`,
`X · (1 - a X^m)' = -(1 - a X^m) · Σ_{k ≥ 1} m a^k X^{mk}`. -/
theorem exAA_uf_factor_logDeriv {R : Type*} [CommRing R] (a : R) (m : ℕ) (hm : 1 ≤ m) :
    X * d⁄dX (1 - C a * X ^ m) = -((1 - C a * X ^ m) * exAA_uf_factorSeries a m) := by
  have h1 : X * d⁄dX (1 - C a * X ^ m) = -(C (a * m) * X ^ m) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [map_sub, derivative_one, derivative_C_mul_X_pow, Nat.add_sub_cancel, zero_sub, mul_neg,
      pow_succ]
    ring
  rw [h1, neg_inj]
  ext n
  rw [coeff_C_mul_X_pow, sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp only [exAA_uf_factorSeries, coeff_mk, Nat.mem_divisors]
  rcases Nat.lt_or_ge n m with hlt | hge
  · have h3 : ¬ (m ∣ n ∧ n ≠ 0) := fun h ↦
      absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1) (by omega)
    have h4 : ¬ m ≤ n := by omega
    have h5 : n ≠ m := by omega
    simp only [h3, h4, h5, ↓reduceIte, mul_zero, sub_zero]
  · obtain ⟨n, rfl⟩ : ∃ k, n = k + m := ⟨n - m, by omega⟩
    have hmpos : 0 < m := by omega
    simp only [Nat.dvd_add_self_right, Nat.add_sub_cancel, le_add_iff_nonneg_left, zero_le,
      ↓reduceIte, Nat.add_div_right _ hmpos]
    by_cases hn0 : n = 0
    · subst hn0
      have hm0 : m ≠ 0 := by omega
      simp [hm0]
      ring
    · by_cases hd : m ∣ n
      · simp [hd, hn0, pow_succ]
        ring
      · simp [hd, hn0]

/-- Logarithmic derivative of a finite product: for `P = ∏_{m=1}^{N} (1 - a_m X^m)`,
`X · P' = -P · Σ_{m=1}^{N} Σ_{k ≥ 1} m a_m^k X^{mk}`. -/
theorem exAA_uf_prod_logDeriv {R : Type*} [CommRing R] (a : ℕ → R) (N : ℕ) :
    X * d⁄dX (∏ m ∈ Finset.Icc 1 N, (1 - C (a m) * X ^ m)) =
      -((∏ m ∈ Finset.Icc 1 N, (1 - C (a m) * X ^ m)) *
        ∑ m ∈ Finset.Icc 1 N, exAA_uf_factorSeries (a m) m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hF := exAA_uf_factor_logDeriv (a (N + 1)) (N + 1) (by omega)
    linear_combination (∏ m ∈ Finset.Icc 1 N, (1 - C (a m) * X ^ m)) * hF +
      (1 - C (a (N + 1)) * X ^ (N + 1)) * ih

/-- The coefficient of `X^n` in `Σ_{m=1}^{n} Σ_{k ≥ 1} m a_m^k X^{mk}` is the divisor sum
`Σ_{m ∣ n} m a_m^{n/m}`. -/
theorem exAA_uf_coeff_sum_factorSeries {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    coeff n (∑ m ∈ Finset.Icc 1 n, exAA_uf_factorSeries (a m) m) =
      ∑ m ∈ n.divisors, (m : R) * a m ^ (n / m) := by
  rw [map_sum]
  simp only [exAA_uf_factorSeries, coeff_mk]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr]
  intro m hm
  exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm, Nat.divisor_le hm⟩

/-- Comparison of logarithmic derivatives: if `X U' = -U b`, `X P' = -P s`, `U ≡ P` modulo
`X^{N+1}` and `U` has constant coefficient `1`, then `b ≡ s` modulo `X^{N+1}`. -/
theorem exAA_uf_logDeriv_congr {R : Type*} [CommRing R] (U P b s : PowerSeries R) (N : ℕ)
    (hU : constantCoeff U = 1) (hUb : X * d⁄dX U = -(U * b)) (hPs : X * d⁄dX P = -(P * s))
    (hdvd : X ^ (N + 1) ∣ U - P) : X ^ (N + 1) ∣ b - s := by
  obtain ⟨W, hW⟩ := hdvd
  have hunit : IsUnit U := isUnit_iff_constantCoeff.mpr (by rw [hU]; exact isUnit_one)
  rw [← hunit.dvd_mul_left]
  have hd : X * d⁄dX (U - P) = X ^ (N + 1) * (X * d⁄dX W + C ((N : R) + 1) * W) := by
    rw [hW, Derivation.leibniz, derivative_X_pow_succ, smul_eq_mul, smul_eq_mul]
    ring
  rw [map_sub, mul_sub, hUb, hPs] at hd
  refine ⟨-(X * d⁄dX W + C ((N : R) + 1) * W) - W * s, ?_⟩
  linear_combination -hd - s * hW

/-- **The divisor relation (field:moments), logarithmic-derivative form.** Let `U` have constant
coefficient `1` and satisfy `X · U' = -U · Σ_{n ≥ 1} B_n X^n` (over a `ℚ`-algebra this says
`U = exp(-Σ_{n ≥ 1} B_n X^n / n)`, see `exAA_expNeg_derivative`). Then
`B_n = Σ_{m ∣ n} m A_m^{n/m}` for every `n ≥ 1`. Valid over any commutative ring. -/
theorem exAA_unitFactor_divisor {R : Type*} [CommRing R] (U : PowerSeries R) (B : ℕ → R)
    (hU : constantCoeff U = 1)
    (hB : X * d⁄dX U = -(U * PowerSeries.mk fun n ↦ if n = 0 then 0 else B n))
    (n : ℕ) (hn : 1 ≤ n) :
    B n = ∑ m ∈ n.divisors, (m : R) * exAA_unitFactor U m ^ (n / m) := by
  have hdvd : X ^ (n + 1) ∣
      U - ∏ m ∈ Finset.Icc 1 n, (1 - C (exAA_unitFactor U m) * X ^ m) := by
    rw [X_pow_dvd_iff]
    intro k hk
    rw [map_sub, exAA_unitFactor_spec U hU n k (by omega), sub_self]
  have key := exAA_uf_logDeriv_congr U _ _ _ n hU hB
    (exAA_uf_prod_logDeriv (exAA_unitFactor U) n) hdvd
  rw [X_pow_dvd_iff] at key
  have h := key n (by omega)
  have hn0 : n ≠ 0 := by omega
  rw [map_sub, coeff_mk, exAA_uf_coeff_sum_factorSeries, sub_eq_zero] at h
  simpa only [hn0, ↓reduceIte] using h

/-- Over a `ℚ`-algebra `R`: the exponent series `-Σ_{n ≥ 1} B_n X^n / n`. -/
noncomputable def exAA_uf_expArg {R : Type*} [CommRing R] [Algebra ℚ R] (B : ℕ → R) :
    PowerSeries R :=
  -(PowerSeries.mk fun n ↦ if n = 0 then 0 else ((n : ℚ)⁻¹ • B n : R))

/-- The exponent series `-Σ_{n ≥ 1} B_n X^n / n` has constant coefficient `0`. -/
theorem exAA_uf_expArg_constantCoeff {R : Type*} [CommRing R] [Algebra ℚ R] (B : ℕ → R) :
    constantCoeff (exAA_uf_expArg B) = 0 := by
  rw [exAA_uf_expArg, map_neg, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  simp

/-- Over a `ℚ`-algebra, `X · (-Σ_{n ≥ 1} B_n X^n / n)' = -Σ_{n ≥ 1} B_n X^n`. -/
theorem exAA_uf_expArg_derivative {R : Type*} [CommRing R] [Algebra ℚ R] (B : ℕ → R) :
    X * d⁄dX (exAA_uf_expArg B) = -(PowerSeries.mk fun n ↦ if n = 0 then 0 else B n) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have hcancel : ((n + 1 : ℕ) : ℚ)⁻¹ • B (n + 1) * ((n : R) + 1) = B (n + 1) := by
      rw [Algebra.smul_def, mul_right_comm, ← Nat.cast_succ,
        ← map_natCast (algebraMap ℚ R) (n + 1), ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), map_one, one_mul]
    rw [coeff_succ_X_mul, coeff_derivative, exAA_uf_expArg, map_neg, map_neg, coeff_mk, coeff_mk]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [neg_mul, hcancel]

/-- Over a `ℚ`-algebra `R`: the formal unit `exp(-Σ_{n ≥ 1} B_n X^n / n)`. -/
noncomputable def exAA_expNeg {R : Type*} [CommRing R] [Algebra ℚ R] (B : ℕ → R) :
    PowerSeries R :=
  (PowerSeries.exp R).subst
    (-(PowerSeries.mk fun n ↦ if n = 0 then 0 else ((n : ℚ)⁻¹ • B n : R)) : PowerSeries R)

/-- `exp(-Σ B_n X^n / n)` has constant coefficient `1`. -/
theorem exAA_expNeg_constantCoeff {R : Type*} [CommRing R] [Algebra ℚ R] (B : ℕ → R) :
    constantCoeff (exAA_expNeg B) = 1 := by
  have h := constantCoeff_subst_of_constantCoeff_zero (exAA_uf_expArg_constantCoeff B) (exp R)
  rw [constantCoeff_exp, map_one] at h
  exact h

/-- The logarithmic derivative of `U = exp(-Σ B_n X^n / n)`: `X · U' = -U · Σ_{n ≥ 1} B_n X^n`. -/
theorem exAA_expNeg_derivative {R : Type*} [CommRing R] [Algebra ℚ R] (B : ℕ → R) :
    X * d⁄dX (exAA_expNeg B) =
      -(exAA_expNeg B * PowerSeries.mk fun n ↦ if n = 0 then 0 else B n) := by
  have hg : HasSubst (exAA_uf_expArg B) :=
    HasSubst.of_constantCoeff_zero' (exAA_uf_expArg_constantCoeff B)
  have hd : d⁄dX (exAA_expNeg B) = exAA_expNeg B * d⁄dX (exAA_uf_expArg B) := by
    have h := derivative_subst (f := exp R) hg
    rw [derivative_exp] at h
    exact h
  rw [hd, mul_left_comm, exAA_uf_expArg_derivative, mul_neg]

/-- Over a `ℚ`-algebra a nonzero natural number can be cancelled: `n x = n y` with `n ≠ 0`
implies `x = y`. -/
theorem exAA_uf_natCast_mul_cancel {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (hn : n ≠ 0)
    (x y : R) (h : (n : R) * x = n * y) : x = y := by
  have hinv : algebraMap ℚ R (n : ℚ)⁻¹ * (n : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R) n, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn),
      map_one]
  calc x = algebraMap ℚ R (n : ℚ)⁻¹ * ((n : R) * x) := by rw [← mul_assoc, hinv, one_mul]
    _ = algebraMap ℚ R (n : ℚ)⁻¹ * ((n : R) * y) := by rw [h]
    _ = y := by rw [← mul_assoc, hinv, one_mul]

/-- Over a `ℚ`-algebra, a power series `W` with `W(0) = 0` and `X W' = -W b`, where `b(0) = 0`,
vanishes: the coefficient of `X^n` in the equation reads `n w_n = -Σ_{i < n} w_i b_{n-i}`. -/
theorem exAA_uf_logDeriv_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R] (b W : PowerSeries R)
    (hb : constantCoeff b = 0) (hW0 : constantCoeff W = 0) (hW : X * d⁄dX W = -(W * b)) :
    W = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, hW0]
    | succ n =>
      have hsum : coeff (n + 1) (W * b) = 0 := by
        rw [coeff_mul]
        refine Finset.sum_eq_zero ?_
        rintro ⟨i, j⟩ hij
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        rcases Nat.lt_or_ge i (n + 1) with hi | hi
        · rw [ih i hi, zero_mul]
        · obtain rfl : j = 0 := by omega
          rw [coeff_zero_eq_constantCoeff_apply, hb, mul_zero]
      have h := congrArg (coeff (n + 1)) hW
      rw [coeff_succ_X_mul, coeff_derivative, map_neg, hsum, neg_zero] at h
      refine exAA_uf_natCast_mul_cancel (n + 1) (by omega) _ _ ?_
      rw [mul_zero, mul_comm, Nat.cast_succ, h]

/-- A power series with constant coefficient `1` and logarithmic derivative `-Σ_{n ≥ 1} B_n X^n`
over a `ℚ`-algebra is `exp(-Σ B_n X^n / n)`. -/
theorem exAA_expNeg_unique {R : Type*} [CommRing R] [Algebra ℚ R] (B : ℕ → R) (U : PowerSeries R)
    (hU : constantCoeff U = 1)
    (hB : X * d⁄dX U = -(U * PowerSeries.mk fun n ↦ if n = 0 then 0 else B n)) :
    U = exAA_expNeg B := by
  have hb : constantCoeff (PowerSeries.mk fun n ↦ if n = 0 then 0 else B n) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  have h0 : constantCoeff (U - exAA_expNeg B) = 0 := by
    rw [map_sub, hU, exAA_expNeg_constantCoeff, sub_self]
  have hW : X * d⁄dX (U - exAA_expNeg B) =
      -((U - exAA_expNeg B) * PowerSeries.mk fun n ↦ if n = 0 then 0 else B n) := by
    rw [map_sub, mul_sub, hB, exAA_expNeg_derivative]
    ring
  exact sub_eq_zero.mp (exAA_uf_logDeriv_eq_zero _ _ hb h0 hW)

/-- **The divisor relation (field:moments)** for the unit `exp(-Σ_{n ≥ 1} B_n X^n / n)` over a
`ℚ`-algebra: its product coefficients `A_n` satisfy `B_n = Σ_{m ∣ n} m A_m^{n/m}` (`n ≥ 1`). -/
theorem exAA_unitFactor_divisor_exp {R : Type*} [CommRing R] [Algebra ℚ R] (B : ℕ → R)
    (n : ℕ) (hn : 1 ≤ n) :
    B n = ∑ m ∈ n.divisors, (m : R) * exAA_unitFactor (exAA_expNeg B) m ^ (n / m) := by
  exact exAA_unitFactor_divisor _ B (exAA_expNeg_constantCoeff B) (exAA_expNeg_derivative B) n hn

/-- **The triangular relation (field:product-recursion)** in division-free form:
`n A_n = B_n - Σ_{m ∣ n, m < n} m A_m^{n/m}` for `n ≥ 1`, under the hypotheses of
`exAA_unitFactor_divisor`. -/
theorem exAA_unitFactor_recursion {R : Type*} [CommRing R] (U : PowerSeries R) (B : ℕ → R)
    (hU : constantCoeff U = 1)
    (hB : X * d⁄dX U = -(U * PowerSeries.mk fun n ↦ if n = 0 then 0 else B n))
    (n : ℕ) (hn : 1 ≤ n) :
    (n : R) * exAA_unitFactor U n =
      B n - ∑ m ∈ n.properDivisors, (m : R) * exAA_unitFactor U m ^ (n / m) := by
  have hn0 : n ≠ 0 := by omega
  have h := exAA_unitFactor_divisor U B hU hB n hn
  rw [← Nat.cons_self_properDivisors hn0, Finset.sum_cons, Nat.div_self (by omega), pow_one]
    at h
  rw [h]
  ring

/-- Over a `ℚ`-algebra the triangular relation (field:product-recursion) determines the product
coefficients: any sequence `A'` with `n A'_n = B_n - Σ_{m ∣ n, m < n} m A'_m^{n/m}` for all
`n ≥ 1` is the sequence of product coefficients of `exp(-Σ B_n X^n / n)`. -/
theorem exAA_unitFactor_eq_of_recursion {R : Type*} [CommRing R] [Algebra ℚ R] (B A' : ℕ → R)
    (h : ∀ n : ℕ, 1 ≤ n → (n : R) * A' n =
      B n - ∑ m ∈ n.properDivisors, (m : R) * A' m ^ (n / m))
    (n : ℕ) (hn : 1 ≤ n) : A' n = exAA_unitFactor (exAA_expNeg B) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine exAA_uf_natCast_mul_cancel n (by omega) _ _ ?_
    rw [h n hn, exAA_unitFactor_recursion _ B (exAA_expNeg_constantCoeff B)
      (exAA_expNeg_derivative B) n hn]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hmd, hmn⟩ := Nat.mem_properDivisors.mp hm
    rw [ih m hmn (Nat.pos_of_dvd_of_pos hmd (by omega))]

end Ising3D
