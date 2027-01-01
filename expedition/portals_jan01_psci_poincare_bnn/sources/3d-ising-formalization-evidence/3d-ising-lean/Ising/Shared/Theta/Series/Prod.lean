import Ising.Shared.Theta.Series.Definitions
import Ising.Shared.Theta.Products.BulkModTwoSeries

/-!
# Stage A0: calculus of the Euler-type products

Stage A0 of the characteristic-two field theorem (see `ThetaTowerDefs.lean`). The
coefficientwise products `thetaTowerProd a = ∏_{n ≥ 1} (1 - qⁿ)^{a n}`

* have the coefficients of every sufficiently long partial product
  (`thetaTowerProd_coeff_of_le`, `thetaTowerProd_X_pow_dvd`);
* commute with a change of coefficients (`thetaTowerProd_map`);
* multiply by adding exponents (`thetaTowerProd_mul`, `thetaTowerProd_pow`,
  `thetaTowerProd_finset_prod`, `thetaTowerProd_zero`), depend only on the exponents of index
  `≥ 1` (`thetaTowerProd_congr`), and have constant coefficient `1`
  (`thetaTowerProd_constantCoeff`);
* satisfy the Frobenius rule `∏ (1 - q^{2n})^{a n} = (∏ (1 - qⁿ)^{a n})²` over `F₂`
  (`thetaTowerProd_frobenius`, iterated in `thetaTowerProd_frobenius_pow`);
* and the Euler product over `ℤ` is Mathlib's pentagonal series
  (`modTwoEtaInt_eq_pentagonal`, the pentagonal number theorem).
-/

open PowerSeries

namespace Ising3D

section General

variable {R : Type*} [CommRing R]

/-- The coefficient of `q^N` in `∏ (1 - qⁿ)^{a n}` is by definition that of the partial product
over `n ≤ N`. -/
theorem thetaTowerProd_coeff (a : ℕ → ℕ) (N : ℕ) :
    coeff N (thetaTowerProd a : R⟦X⟧) =
      coeff N (∏ n ∈ Finset.range N, (1 - X ^ (n + 1) : R⟦X⟧) ^ a (n + 1)) := by
  rw [thetaTowerProd, coeff_mk]

/-- Each factor `(1 - q^k)^a` is congruent to `1` modulo `q^k`. -/
theorem thetaTowerProd_factor_dvd (k a : ℕ) :
    (X : R⟦X⟧) ^ k ∣ (1 - X ^ k : R⟦X⟧) ^ a - 1 := by
  have h := sub_dvd_pow_sub_pow (1 - X ^ k : R⟦X⟧) 1 a
  rw [one_pow, show (1 - X ^ k : R⟦X⟧) - 1 = -X ^ k by ring] at h
  exact (neg_dvd.mp h)

/-- Stability of the partial products: the coefficient of `q^N` in the partial product over
`n ≤ M` is the coefficient of `q^N` in `∏ (1 - qⁿ)^{a n}`, for every `M ≥ N`. -/
theorem thetaTowerProd_coeff_of_le (a : ℕ → ℕ) {N M : ℕ} (h : N ≤ M) :
    coeff N (∏ n ∈ Finset.range M, (1 - X ^ (n + 1) : R⟦X⟧) ^ a (n + 1)) =
      coeff N (thetaTowerProd a : R⟦X⟧) := by
  rw [thetaTowerProd_coeff]
  induction M, h using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    obtain ⟨c, hc⟩ := thetaTowerProd_factor_dvd (R := R) (M + 1) (a (M + 1))
    rw [Finset.prod_range_succ, eq_add_of_sub_eq hc, mul_add, mul_one, map_add, ih,
      mul_left_comm, coeff_X_pow_mul']
    simp only [show ¬ (M + 1 ≤ N) by omega, ↓reduceIte, zero_add]

/-- The product `∏ (1 - qⁿ)^{a n}` is congruent modulo `q^{N+1}` to its partial product over
`n ≤ M`, for every `M ≥ N`. -/
theorem thetaTowerProd_X_pow_dvd (a : ℕ → ℕ) {N M : ℕ} (h : N ≤ M) :
    (X : R⟦X⟧) ^ (N + 1) ∣ (thetaTowerProd a : R⟦X⟧) -
      ∏ n ∈ Finset.range M, (1 - X ^ (n + 1) : R⟦X⟧) ^ a (n + 1) := by
  rw [bulkModTwo_X_pow_dvd_sub_iff]
  intro k hk
  rw [thetaTowerProd_coeff_of_le a (show k ≤ M by omega)]

/-- The product with all exponents zero is `1`. -/
theorem thetaTowerProd_zero : (thetaTowerProd 0 : R⟦X⟧) = 1 := by
  ext N
  simp [thetaTowerProd_coeff]

/-- The products `∏ (1 - qⁿ)^{a n}` have constant coefficient `1`. -/
theorem thetaTowerProd_constantCoeff (a : ℕ → ℕ) :
    constantCoeff (thetaTowerProd a : R⟦X⟧) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, thetaTowerProd_coeff]
  simp

/-- The products commute with reduction of coefficients. -/
theorem thetaTowerProd_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : ℕ → ℕ) :
    map f (thetaTowerProd a : R⟦X⟧) = thetaTowerProd a := by
  ext N
  rw [coeff_map, thetaTowerProd_coeff, thetaTowerProd_coeff, ← coeff_map]
  simp only [map_prod, map_pow, map_sub, map_one, PowerSeries.map_X]

/-- The product of two products is the product with summed exponents. -/
theorem thetaTowerProd_mul {R : Type*} [CommRing R] (a b : ℕ → ℕ) :
    (thetaTowerProd a : R⟦X⟧) * thetaTowerProd b = thetaTowerProd (a + b) := by
  ext N
  have ha := thetaTowerProd_X_pow_dvd (R := R) a (le_refl N)
  have hb := thetaTowerProd_X_pow_dvd (R := R) b (le_refl N)
  have h : (X : R⟦X⟧) ^ (N + 1) ∣ (thetaTowerProd a : R⟦X⟧) * thetaTowerProd b -
      (∏ n ∈ Finset.range N, (1 - X ^ (n + 1) : R⟦X⟧) ^ a (n + 1)) *
        ∏ n ∈ Finset.range N, (1 - X ^ (n + 1) : R⟦X⟧) ^ b (n + 1) := by
    have h1 : (thetaTowerProd a : R⟦X⟧) * thetaTowerProd b -
        (∏ n ∈ Finset.range N, (1 - X ^ (n + 1) : R⟦X⟧) ^ a (n + 1)) *
          ∏ n ∈ Finset.range N, (1 - X ^ (n + 1) : R⟦X⟧) ^ b (n + 1) =
        ((thetaTowerProd a : R⟦X⟧) -
          ∏ n ∈ Finset.range N, (1 - X ^ (n + 1) : R⟦X⟧) ^ a (n + 1)) * thetaTowerProd b +
        (∏ n ∈ Finset.range N, (1 - X ^ (n + 1) : R⟦X⟧) ^ a (n + 1)) *
          ((thetaTowerProd b : R⟦X⟧) -
            ∏ n ∈ Finset.range N, (1 - X ^ (n + 1) : R⟦X⟧) ^ b (n + 1)) := by
      ring
    rw [h1]
    exact dvd_add (ha.mul_right _) (hb.mul_left _)
  rw [(bulkModTwo_X_pow_dvd_sub_iff (N + 1) _ _).mp h N (Nat.lt_succ_self N),
    thetaTowerProd_coeff, ← Finset.prod_mul_distrib]
  simp only [Pi.add_apply, pow_add]

/-- Powers of products. -/
theorem thetaTowerProd_pow {R : Type*} [CommRing R] (a : ℕ → ℕ) (c : ℕ) :
    (thetaTowerProd a : R⟦X⟧) ^ c = thetaTowerProd (c • a) := by
  induction c with
  | zero => rw [pow_zero, zero_smul, thetaTowerProd_zero]
  | succ c ih => rw [pow_succ, ih, thetaTowerProd_mul, succ_nsmul]

/-- The product `∏ (1 - qⁿ)^{a n}` depends only on the exponents `a n` with `n ≥ 1`. -/
theorem thetaTowerProd_congr {R : Type*} [CommRing R] {a b : ℕ → ℕ}
    (h : ∀ n, 0 < n → a n = b n) : (thetaTowerProd a : R⟦X⟧) = thetaTowerProd b := by
  ext N
  rw [thetaTowerProd_coeff, thetaTowerProd_coeff]
  congr 1
  exact Finset.prod_congr rfl fun n _ ↦ by rw [h (n + 1) (Nat.succ_pos n)]

/-- A finite product of products is the product with summed exponents. -/
theorem thetaTowerProd_finset_prod {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (a : ι → ℕ → ℕ) :
    ∏ i ∈ s, (thetaTowerProd (a i) : R⟦X⟧) = thetaTowerProd (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, thetaTowerProd_zero]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, thetaTowerProd_mul]

end General

/-- Reindexing of the partial products for the Frobenius rule: over `F₂`,
`∏_{m ≤ 2N} (1 - q^m)^{[m even] a(m/2)} = (∏_{n ≤ N} (1 - qⁿ)^{a n})²`. -/
theorem thetaTowerProd_frobenius_partial (a : ℕ → ℕ) (N : ℕ) :
    ∏ n ∈ Finset.range (2 * N), (1 - X ^ (n + 1) : (ZMod 2)⟦X⟧) ^
        (if (n + 1) % 2 = 0 then a ((n + 1) / 2) else 0) =
      (∏ n ∈ Finset.range N, (1 - X ^ (n + 1) : (ZMod 2)⟦X⟧) ^ a (n + 1)) ^ 2 := by
  have hchar : CharP (ZMod 2)⟦X⟧ 2 := bulkModTwo_charP
  induction N with
  | zero => simp
  | succ N ih =>
    have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := CharTwo.two_eq_zero
    have hsq : (1 - X ^ (N + 1) : (ZMod 2)⟦X⟧) ^ 2 = 1 - X ^ (2 * N + 1 + 1) := by
      rw [show 2 * N + 1 + 1 = (N + 1) * 2 by ring, pow_mul]
      linear_combination ((X : (ZMod 2)⟦X⟧) ^ (N + 1) * X ^ (N + 1) - X ^ (N + 1)) * h2
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, Finset.prod_range_succ, mul_pow, ← pow_mul,
      mul_comm (a (N + 1)) 2, pow_mul, hsq]
    have e1 : (2 * N + 1) % 2 ≠ 0 := by omega
    have e2 : (2 * N + 1 + 1) % 2 = 0 := by omega
    have e3 : (2 * N + 1 + 1) / 2 = N + 1 := by omega
    simp only [e1, e2, e3, ↓reduceIte, pow_zero, mul_one]

/-- Frobenius on products in characteristic two: `∏ (1 - q^{2n})^{a n} = (∏ (1 - qⁿ)^{a n})²`. -/
theorem thetaTowerProd_frobenius (a : ℕ → ℕ) :
    (thetaTowerProd (fun n ↦ if n % 2 = 0 then a (n / 2) else 0) : (ZMod 2)⟦X⟧) =
      thetaTowerProd a ^ 2 := by
  ext N
  have ha := thetaTowerProd_X_pow_dvd (R := ZMod 2) a (le_refl N)
  have h : (X : (ZMod 2)⟦X⟧) ^ (N + 1) ∣ (thetaTowerProd a : (ZMod 2)⟦X⟧) ^ 2 -
      (∏ n ∈ Finset.range N, (1 - X ^ (n + 1) : (ZMod 2)⟦X⟧) ^ a (n + 1)) ^ 2 :=
    dvd_trans ha (sub_dvd_pow_sub_pow _ _ 2)
  rw [(bulkModTwo_X_pow_dvd_sub_iff (N + 1) _ _).mp h N (Nat.lt_succ_self N),
    ← thetaTowerProd_frobenius_partial,
    ← thetaTowerProd_coeff_of_le _ (show N ≤ 2 * N by omega)]

/-- Iterated Frobenius on products in characteristic two:
`∏ (1 - q^{2^k n})^{a n} = (∏ (1 - qⁿ)^{a n})^{2^k}`. -/
theorem thetaTowerProd_frobenius_pow (a : ℕ → ℕ) (k : ℕ) :
    (thetaTowerProd (fun n ↦ if n % 2 ^ k = 0 then a (n / 2 ^ k) else 0) : (ZMod 2)⟦X⟧) =
      thetaTowerProd a ^ 2 ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_one]
    exact thetaTowerProd_congr fun n _ ↦ by simp [Nat.mod_one]
  | succ k ih =>
    rw [pow_succ, pow_mul, ← ih, ← thetaTowerProd_frobenius]
    refine thetaTowerProd_congr fun n _ ↦ ?_
    have hdiv : n / (2 ^ k * 2) = n / 2 / 2 ^ k := by
      rw [Nat.div_div_eq_div_mul, mul_comm]
    have hpos : 0 < 2 ^ k := by positivity
    by_cases h2 : n % 2 = 0
    · obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t := ⟨n / 2, by omega⟩
      have h3 : 2 * t % (2 ^ k * 2) = 2 * (t % 2 ^ k) := by
        rw [mul_comm (2 ^ k) 2, Nat.mul_mod_mul_left]
      have h4 : 2 * t / 2 = t := by omega
      simp only [h2, ↓reduceIte, hdiv, h3, h4]
      by_cases h5 : t % 2 ^ k = 0
      · simp only [h5, mul_zero, ↓reduceIte]
      · have h6 : 2 * (t % 2 ^ k) ≠ 0 := by omega
        simp only [h5, h6, ↓reduceIte]
    · have h3 : n % (2 ^ k * 2) ≠ 0 := by
        intro h0
        have h4 := Nat.mod_mod_of_dvd n (Dvd.intro_left (2 ^ k) rfl : 2 ∣ 2 ^ k * 2)
        rw [h0] at h4
        exact h2 h4.symm
      simp only [h2, h3, ↓reduceIte]

/-- The Euler product is Mathlib's pentagonal series (pentagonal number theorem). -/
theorem modTwoEtaInt_eq_pentagonal : modTwoEtaInt = pentagonalSeries ℤ := by
  ext N
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp (coeff_prod_one_sub_X_pow_eventually_eq ℤ N)
  obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range s
  have h1 : s ≤ Finset.range (max N M) :=
    hM.trans (Finset.range_mono (le_max_right N M))
  rw [modTwoEtaInt, ← thetaTowerProd_coeff_of_le _ (le_max_left N M), ← hs _ h1]
  simp only [pow_one]

end Ising3D
