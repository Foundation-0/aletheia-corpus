import Ising.Shared.Isotropic.Partition.ModTwoDescent
import Ising.Shared.Theta.Products.BulkModTwoSeries

/-!
# Constant-one odd roots over `ℤ_(2)` and reduction modulo two (proof of `prop:det`, l.1441-1445)

"For odd `v` and a unit `U₀ = 1 + Σ_{j ≥ 1} c_j z^j ∈ ℤ_(2)⟦z⟧`, the constant-one `v`th root of
`U₀` is determined recursively by `r_0 = 1`,
`r_n = v⁻¹ (c_n - [z^n] (Σ_{j<n} r_j z^j)^v)` (`n ≥ 1`). Because `v` is odd, every coefficient
`r_n` belongs to `ℤ_(2)`, and the same recursion modulo two shows that taking this root commutes
with reduction." (audit entry DTp9; the library avoided roots, using the injectivity of odd
powers `bulkModTwo_X_pow_dvd_sub_of_pow` only.)

Statements, for a commutative ring `R` in which the natural number `v` is invertible:

* `combQI_root_unique` (proved): two series with constant term `1` and the same `v`th power are
  equal;
* `combQI_root_exists`: every series with constant term `1` has a `v`th root with constant
  term `1`;
* `combQI_root_recursion`: the recursion of the manuscript for the coefficients of the root;

and for `R = ℤ_(2)` (`combQI_ZLoc`, CombQIDescent.lean), `v` odd:

* `combQI_ZLoc_isUnit_of_odd`: odd integers are units of `ℤ_(2)`;
* `combQI_oddRoot_ZLoc`: existence and uniqueness of the constant-one `v`th root in `ℤ_(2)⟦z⟧`;
* `combQI_oddRoot_rat`: the constant-one `v`th root in `ℚ⟦z⟧` of a unit of `ℤ_(2)⟦z⟧` has
  coefficients in `ℤ_(2)`;
* `combQI_oddRoot_reduction`: the reduction modulo two of the root is the constant-one `v`th
  root of the reduction ("taking this root commutes with reduction").

The last three are consequences of `combQI_root_exists` and `combQI_root_unique`.
-/

set_option autoImplicit false

open PowerSeries

namespace Ising3D

noncomputable section

/-- **Uniqueness of constant-one roots.** If `v` is invertible in `R` and `a`, `b` are power
series with constant term `1` and `a ^ v = b ^ v`, then `a = b`. -/
theorem combQI_root_unique {R : Type*} [CommRing R] {v : ℕ} (hv : IsUnit (v : R))
    {a b : PowerSeries R} (ha : constantCoeff a = 1) (hb : constantCoeff b = 1)
    (h : a ^ v = b ^ v) : a = b := by
  refine bulkModTwo_eq_of_forall_X_pow_dvd a b fun m ↦ ?_
  refine bulkModTwo_X_pow_dvd_sub_of_pow v m hv a b ha hb ?_
  rw [h, sub_self]
  exact dvd_zero _

/-- **Existence of constant-one roots** (l.1441-1444). If `v` is invertible in `R`, every power
series `U` over `R` with constant term `1` has a `v`th root with constant term `1`.

Proof: by induction there is, for every `n`, a series `ρ_n` with constant term `1` and
`ρ_n ^ v ≡ U` modulo `X ^ (n+1)` (correct the coefficient of index `n + 1` by
`v⁻¹ (c_{n+1} - [z^{n+1}] ρ_n ^ v)`, the step of the manuscript's recursion; the binomial
expansion is `Polynomial.powAddExpansion`); by the injectivity of `v`th powers modulo `X ^ m`
(`bulkModTwo_X_pow_dvd_sub_of_pow`) the coefficients of the `ρ_n` stabilise, and the limit is
the root. -/
theorem combQI_root_exists {R : Type*} [CommRing R] {v : ℕ} (hv : IsUnit (v : R))
    (U : PowerSeries R) (hU : constantCoeff U = 1) :
    ∃ r : PowerSeries R, constantCoeff r = 1 ∧ r ^ v = U := by
  obtain ⟨w, hw⟩ := hv.exists_right_inv
  -- approximations modulo `X ^ (n + 1)`
  have happ : ∀ n : ℕ, ∃ r : PowerSeries R, constantCoeff r = 1 ∧
      (X : PowerSeries R) ^ (n + 1) ∣ r ^ v - U := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, map_one _, ?_⟩
      rw [zero_add, pow_one, one_pow, X_dvd_iff, map_sub, map_one, hU, sub_self]
    | succ n ih =>
      obtain ⟨r, hr, hdvd⟩ := ih
      obtain ⟨a, ha⟩ : ∃ a : R, a = w * (coeff (n + 1) U - coeff (n + 1) (r ^ v)) := ⟨_, rfl⟩
      refine ⟨r + C a * X ^ (n + 1), ?_, ?_⟩
      · rw [map_add, hr, map_mul, map_pow, constantCoeff_X, zero_pow (Nat.succ_ne_zero n),
          mul_zero, add_zero]
      · obtain ⟨k, hk⟩ := Polynomial.powAddExpansion r (C a * X ^ (n + 1)) v
        rw [bulkModTwo_X_pow_dvd_sub_iff] at hdvd ⊢
        intro j hj
        have e1 : (v : PowerSeries R) * r ^ (v - 1) * (C a * X ^ (n + 1)) =
            ((v : PowerSeries R) * r ^ (v - 1) * C a) * X ^ (n + 1) := by ring
        have e2 : k * (C a * X ^ (n + 1)) ^ 2 =
            (k * C a ^ 2 * X ^ (n + 1)) * X ^ (n + 1) := by ring
        rw [hk, map_add, map_add, e1, e2, coeff_mul_X_pow', coeff_mul_X_pow']
        by_cases hjn : j < n + 1
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
          exact hdvd j hjn
        · have hj' : j = n + 1 := by omega
          subst hj'
          have c1 : constantCoeff ((v : PowerSeries R) * r ^ (v - 1) * C a) = (v : R) * a := by
            rw [map_mul, map_mul, map_natCast, map_pow, hr, one_pow, mul_one, constantCoeff_C]
          have c2 : constantCoeff (k * C a ^ 2 * X ^ (n + 1)) = 0 := by
            rw [map_mul, map_pow _ X, constantCoeff_X, zero_pow (Nat.succ_ne_zero n), mul_zero]
          rw [ite_eq_left le_rfl, ite_eq_left le_rfl, Nat.sub_self,
            coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, c1, c2,
            add_zero, ha, ← mul_assoc, hw, one_mul]
          ring
  choose ρ hρ1 hρ using happ
  -- the coefficients stabilise
  have hcoh : ∀ n k, k ≤ n → coeff k (ρ n) = coeff k (ρ k) := by
    intro n k hkn
    have h2 : (X : PowerSeries R) ^ (k + 1) ∣ ρ n ^ v - U :=
      dvd_trans (pow_dvd_pow _ (by omega)) (hρ n)
    have h3 := dvd_sub h2 (hρ k)
    have e : ρ n ^ v - U - (ρ k ^ v - U) = ρ n ^ v - ρ k ^ v := by ring
    rw [e] at h3
    have h4 := bulkModTwo_X_pow_dvd_sub_of_pow v (k + 1) hv (ρ n) (ρ k) (hρ1 n) (hρ1 k) h3
    exact (bulkModTwo_X_pow_dvd_sub_iff _ _ _).mp h4 k (Nat.lt_succ_self k)
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : PowerSeries R, r₀ = PowerSeries.mk fun k ↦ coeff k (ρ k) := ⟨_, rfl⟩
  refine ⟨r₀, ?_, ?_⟩
  · rw [hr₀, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_zero_eq_constantCoeff_apply,
      hρ1]
  · refine bulkModTwo_eq_of_forall_X_pow_dvd _ _ fun m ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [pow_zero]
      exact one_dvd _
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have h1 : (X : PowerSeries R) ^ (n + 1) ∣ r₀ - ρ n := by
        rw [bulkModTwo_X_pow_dvd_sub_iff]
        intro k hk
        rw [hr₀, coeff_mk, hcoh n k (by omega)]
      have h2 := dvd_trans h1 (sub_dvd_pow_sub_pow r₀ (ρ n) v)
      have h3 := dvd_add h2 (hρ n)
      have e : r₀ ^ v - ρ n ^ v + (ρ n ^ v - U) = r₀ ^ v - U := by ring
      rwa [e] at h3

/-- **The recursion for the root** (l.1441-1444): if `r` has constant term `1` and `r ^ v = U`,
then for `n ≥ 1`, `v r_n = c_n - [z^n] (Σ_{j<n} r_j z^j)^v`, where `c_n = [z^n] U` and
`Σ_{j<n} r_j z^j` is the truncation `PowerSeries.trunc n r` (the manuscript writes
`r_n = v⁻¹ (…)`; no invertibility of `v` is needed for this form). -/
theorem combQI_root_recursion {R : Type*} [CommRing R] {v : ℕ} (U r : PowerSeries R)
    (hr : constantCoeff r = 1) (hrU : r ^ v = U) (n : ℕ) (hn : 1 ≤ n) :
    (v : R) * coeff n r = coeff n U - coeff n ((trunc n r : PowerSeries R) ^ v) := by
  obtain ⟨P, hP⟩ : ∃ P : PowerSeries R, P = (trunc n r : PowerSeries R) := ⟨_, rfl⟩
  have hPc : ∀ k, coeff k P = if k < n then coeff k r else 0 := fun k ↦ by
    rw [hP, Polynomial.coeff_coe, coeff_trunc]
  have hdvd : (X : PowerSeries R) ^ n ∣ r - P := by
    rw [X_pow_dvd_iff]
    intro k hk
    rw [map_sub, hPc, ite_eq_left hk, sub_self]
  obtain ⟨s, hs⟩ := hdvd
  have hrP : r = P + X ^ n * s := by
    rw [← hs]
    ring
  have hP0 : constantCoeff P = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hPc, ite_eq_left (by omega),
      coeff_zero_eq_constantCoeff_apply, hr]
  have hs0 : coeff n r = constantCoeff s := by
    have h1 := coeff_X_pow_mul s n 0
    rw [zero_add] at h1
    rw [hrP, map_add, hPc, ite_eq_right (lt_irrefl n), zero_add, h1,
      coeff_zero_eq_constantCoeff_apply]
  obtain ⟨k, hk⟩ := Polynomial.powAddExpansion P (X ^ n * s) v
  have hU' : coeff n U = coeff n (P ^ v) + (v : R) * constantCoeff s := by
    have e1 : (v : PowerSeries R) * P ^ (v - 1) * (X ^ n * s) =
        X ^ n * ((v : PowerSeries R) * P ^ (v - 1) * s) := by ring
    have e2 : k * (X ^ n * s) ^ 2 = X ^ n * (k * s ^ 2 * X ^ n) := by ring
    have h1 := coeff_X_pow_mul ((v : PowerSeries R) * P ^ (v - 1) * s) n 0
    have h2 := coeff_X_pow_mul (k * s ^ 2 * X ^ n) n 0
    rw [zero_add] at h1 h2
    have c1 : constantCoeff ((v : PowerSeries R) * P ^ (v - 1) * s) =
        (v : R) * constantCoeff s := by
      rw [map_mul, map_mul, map_natCast, map_pow, hP0, one_pow, mul_one]
    have c2 : constantCoeff (k * s ^ 2 * X ^ n) = 0 := by
      rw [map_mul, map_pow _ X, constantCoeff_X, zero_pow (by omega), mul_zero]
    rw [← hrU, hrP, hk, map_add, map_add, e1, e2, h1, h2, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, c1, c2, add_zero]
  rw [← hP, hs0, hU']
  ring

/-! ## The ring `ℤ_(2)` -/

/-- Odd natural numbers are units of `ℤ_(2)`. -/
theorem combQI_ZLoc_isUnit_of_odd {v : ℕ} (hv : Odd v) : IsUnit ((v : ℕ) : combQI_ZLoc) := by
  have hmem : ((v : ℕ) : ℤ) ∈ (Ideal.span {(2 : ℤ)}).primeCompl := by
    rw [combQI_mem_primeCompl_iff]
    intro h2
    have : (2 : ℕ) ∣ v := by exact_mod_cast h2
    exact (Nat.not_even_iff_odd.mpr hv) (even_iff_two_dvd.mpr this)
  have h := IsLocalization.map_units combQI_ZLoc
    (⟨((v : ℕ) : ℤ), hmem⟩ : (Ideal.span {(2 : ℤ)}).primeCompl)
  simpa using h

/-- **The constant-one odd root over `ℤ_(2)`** (l.1441-1445): for odd `v`, a series
`U₀ ∈ 1 + zℤ_(2)⟦z⟧` has exactly one `v`th root in `1 + zℤ_(2)⟦z⟧`. -/
theorem combQI_oddRoot_ZLoc {v : ℕ} (hv : Odd v) (U : PowerSeries combQI_ZLoc)
    (hU : constantCoeff U = 1) :
    ∃! r : PowerSeries combQI_ZLoc, constantCoeff r = 1 ∧ r ^ v = U := by
  obtain ⟨r, hr1, hrU⟩ := combQI_root_exists (combQI_ZLoc_isUnit_of_odd hv) U hU
  exact ⟨r, ⟨hr1, hrU⟩, fun s hs ↦
    combQI_root_unique (combQI_ZLoc_isUnit_of_odd hv) hs.1 hr1 (hs.2.trans hrU.symm)⟩

/-- A ring homomorphism maps series with constant term `1` to series with constant term `1`. -/
theorem combQI_constantCoeff_map_one {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {r : PowerSeries R} (hr : constantCoeff r = 1) :
    constantCoeff (PowerSeries.map φ r) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hr,
    map_one]

/-- **The rational root has `2`-integral coefficients** (l.1445: "every coefficient `r_n`
belongs to `ℤ_(2)`"): for odd `v` and `U₀ ∈ 1 + zℤ_(2)⟦z⟧`, every `v`th root with constant term
`1` in `ℚ⟦z⟧` of (the image of) `U₀` comes from `ℤ_(2)⟦z⟧`. -/
theorem combQI_oddRoot_rat {v : ℕ} (hv : Odd v) (U : PowerSeries combQI_ZLoc)
    (hU : constantCoeff U = 1) (s : PowerSeries ℚ) (hs : constantCoeff s = 1)
    (hsU : s ^ v = PowerSeries.map combQI_ZLoc_toRat U) :
    ∃ r : PowerSeries combQI_ZLoc, constantCoeff r = 1 ∧ r ^ v = U ∧
      PowerSeries.map combQI_ZLoc_toRat r = s := by
  obtain ⟨r, hr1, hrU⟩ := combQI_root_exists (combQI_ZLoc_isUnit_of_odd hv) U hU
  refine ⟨r, hr1, hrU, ?_⟩
  have hvQ : IsUnit ((v : ℕ) : ℚ) := by
    refine (Nat.cast_ne_zero.mpr ?_ : ((v : ℕ) : ℚ) ≠ 0).isUnit
    rintro rfl
    exact (Nat.not_odd_iff_even.mpr ⟨0, rfl⟩) hv
  refine combQI_root_unique hvQ (combQI_constantCoeff_map_one _ hr1) hs ?_
  rw [← map_pow, hrU, hsU]

/-- **Taking the odd root commutes with reduction modulo two** (l.1445): for odd `v`, if
`r ∈ 1 + zℤ_(2)⟦z⟧` is the `v`th root of `U₀`, then the reduction `r̄` is the constant-one `v`th
root of `Ū₀` in `𝔽₂⟦z⟧`: it is a root, and it is the only one with constant term `1`. -/
theorem combQI_oddRoot_reduction {v : ℕ} (hv : Odd v) (U r : PowerSeries combQI_ZLoc)
    (hr : constantCoeff r = 1) (hrU : r ^ v = U) :
    constantCoeff (PowerSeries.map combQI_ZLoc_red r) = 1 ∧
      PowerSeries.map combQI_ZLoc_red r ^ v = PowerSeries.map combQI_ZLoc_red U ∧
      ∀ s : PowerSeries (ZMod 2), constantCoeff s = 1 →
        s ^ v = PowerSeries.map combQI_ZLoc_red U → s = PowerSeries.map combQI_ZLoc_red r := by
  have h1 := combQI_constantCoeff_map_one combQI_ZLoc_red hr
  have h2 : PowerSeries.map combQI_ZLoc_red r ^ v = PowerSeries.map combQI_ZLoc_red U := by
    rw [← map_pow, hrU]
  exact ⟨h1, h2, fun s hs hsU ↦
    bulkModTwo_pow_injective_of_odd hv s _ hs h1 (hsU.trans h2.symm)⟩

end

end Ising3D
