import Ising.Shared.Foundations.Prelude

/-!
# Bulk identity modulo two: formal power series lemmas

Elementary facts on formal power series used in the assembly of the identity
`Ḡ(z)² = (1 + z²)³ Φ̄(z / (1 + z²))` (file `BulkModTwoGlue`).

## Congruences modulo `X ^ m`

The congruence `a ≡ b mod X ^ m` is written `X ^ m ∣ a - b`.

* `bulkModTwo_X_pow_dvd_sub_iff`: `X ^ m ∣ a - b` iff the coefficients of `a` and `b` of index
  `< m` agree; `bulkModTwo_eq_of_forall_X_pow_dvd`: two series congruent modulo every `X ^ m`
  are equal.
* `bulkModTwo_X_pow_dvd_sub_of_pow` (**injectivity of `v`-th powers modulo `X ^ m`**): over a
  commutative ring in which the natural number `v` is invertible, `a ^ v ≡ b ^ v mod X ^ m`
  implies `a ≡ b mod X ^ m` for series `a`, `b` of constant term `1`. In characteristic two
  every odd `v` qualifies: `bulkModTwo_X_pow_dvd_sub_of_odd_pow`,
  `bulkModTwo_coeff_eq_of_odd_pow` (coefficient form), `bulkModTwo_pow_injective_of_odd`.
* `bulkModTwo_X_pow_dvd_subst`: substituting a series without constant term preserves
  congruences modulo `X ^ m`; `bulkModTwo_constantCoeff_subst`: it preserves the constant term.

## Characteristic two and the field with two elements

* `bulkModTwo_charP`: power series over a ring of characteristic two have characteristic two;
  `bulkModTwo_one_add_X_sq`: `(1 + X)² = 1 + X²`.
* Over `ZMod 2`: `bulkModTwo_expand_two`, `bulkModTwo_subst_X_sq` (`f(z²) = f(z)²`),
  `bulkModTwo_subst_X_pow_four` (`f(z⁴) = f(z²)²`), `bulkModTwo_coeff_two_mul_sq`,
  `bulkModTwo_coeff_two_mul_add_one_sq` (coefficients of a square),
  `bulkModTwo_eq_sq_of_coeff` (a series in `z²` is a square), `bulkModTwo_sq_injective`.

## Miscellany

* `bulkModTwo_map_subst_X_sq`, `bulkModTwo_constantCoeff_map`: `f(z²)` and the constant term
  commute with a change of coefficients.
* `bulkModTwo_one_add_X_sq_mul_inv`, `bulkModTwo_ratio_mul`, `bulkModTwo_constantCoeff_ratio`,
  `bulkModTwo_inv_eq_invOfUnit`: the series `w = z / (1 + z²)` over a field.
-/

open PowerSeries

namespace Ising3D

/-! ### Congruences modulo `X ^ m` -/

section General

variable {R : Type*} [CommRing R]

/-- The congruence `a ≡ b mod X ^ m` of formal power series means that the coefficients of
`a` and `b` of index `< m` agree. -/
theorem bulkModTwo_X_pow_dvd_sub_iff (m : ℕ) (a b : PowerSeries R) :
    (X : PowerSeries R) ^ m ∣ a - b ↔ ∀ k < m, coeff k a = coeff k b := by
  rw [PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

/-- Two formal power series which are congruent modulo `X ^ m` for every `m` are equal. -/
theorem bulkModTwo_eq_of_forall_X_pow_dvd (a b : PowerSeries R)
    (h : ∀ m : ℕ, (X : PowerSeries R) ^ m ∣ a - b) : a = b := by
  ext k
  exact (bulkModTwo_X_pow_dvd_sub_iff (k + 1) a b).mp (h (k + 1)) k (Nat.lt_succ_self k)

/-- **Injectivity of `v`-th powers modulo `X ^ m`.** Let `v` be a natural number which is
invertible in the commutative ring `R`, and let `a`, `b` be formal power series over `R` with
constant term `1`. If `a ^ v ≡ b ^ v mod X ^ m`, then `a ≡ b mod X ^ m`. Indeed
`a ^ v - b ^ v = (∑_{i < v} a ^ i b ^ (v - 1 - i)) (a - b)` and the sum has constant term
`v`, so it is a unit. -/
theorem bulkModTwo_X_pow_dvd_sub_of_pow (v m : ℕ) (hv : IsUnit (v : R)) (a b : PowerSeries R)
    (ha : constantCoeff a = 1) (hb : constantCoeff b = 1)
    (h : (X : PowerSeries R) ^ m ∣ a ^ v - b ^ v) : (X : PowerSeries R) ^ m ∣ a - b := by
  have hs : IsUnit (∑ i ∈ Finset.range v, a ^ i * b ^ (v - 1 - i)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa [ha, hb] using hv
  rw [← geom_sum₂_mul] at h
  exact hs.dvd_mul_left.mp h

/-- In a ring of characteristic two an odd natural number is equal to `1`. -/
theorem bulkModTwo_natCast_of_odd [CharP R 2] {v : ℕ} (hv : Odd v) : (v : R) = 1 := by
  obtain ⟨k, rfl⟩ := hv
  push_cast
  rw [CharTwo.two_eq_zero, zero_mul, zero_add]

/-- **Injectivity of odd powers modulo `X ^ m` in characteristic two.** Let `R` be a
commutative ring of characteristic two, `v` odd, and `a`, `b` formal power series over `R` with
constant term `1`. If `a ^ v ≡ b ^ v mod X ^ m`, then `a ≡ b mod X ^ m`. -/
theorem bulkModTwo_X_pow_dvd_sub_of_odd_pow [CharP R 2] {v : ℕ} (hv : Odd v) (m : ℕ)
    (a b : PowerSeries R) (ha : constantCoeff a = 1) (hb : constantCoeff b = 1)
    (h : (X : PowerSeries R) ^ m ∣ a ^ v - b ^ v) : (X : PowerSeries R) ^ m ∣ a - b := by
  refine bulkModTwo_X_pow_dvd_sub_of_pow v m ?_ a b ha hb h
  rw [bulkModTwo_natCast_of_odd hv]
  exact isUnit_one

/-- Coefficient form of the injectivity of odd powers in characteristic two: if `a` and `b`
have constant term `1`, `v` is odd and the coefficients of `a ^ v` and `b ^ v` of index `< m`
agree, then the coefficients of `a` and `b` of index `< m` agree. -/
theorem bulkModTwo_coeff_eq_of_odd_pow [CharP R 2] {v : ℕ} (hv : Odd v) (m : ℕ)
    (a b : PowerSeries R) (ha : constantCoeff a = 1) (hb : constantCoeff b = 1)
    (h : ∀ k < m, coeff k (a ^ v) = coeff k (b ^ v)) : ∀ k < m, coeff k a = coeff k b :=
  (bulkModTwo_X_pow_dvd_sub_iff m a b).mp
    (bulkModTwo_X_pow_dvd_sub_of_odd_pow hv m a b ha hb
      ((bulkModTwo_X_pow_dvd_sub_iff m _ _).mpr h))

/-- In characteristic two, formal power series with constant term `1` having the same `v`-th
power, `v` odd, are equal. -/
theorem bulkModTwo_pow_injective_of_odd [CharP R 2] {v : ℕ} (hv : Odd v) (a b : PowerSeries R)
    (ha : constantCoeff a = 1) (hb : constantCoeff b = 1) (h : a ^ v = b ^ v) : a = b := by
  refine bulkModTwo_eq_of_forall_X_pow_dvd a b fun m ↦ ?_
  refine bulkModTwo_X_pow_dvd_sub_of_odd_pow hv m a b ha hb ?_
  rw [h, sub_self]
  exact dvd_zero _

/-- Substituting a formal power series `w` without constant term preserves congruences modulo
`X ^ m`: if `f ≡ g mod X ^ m` then `f(w) ≡ g(w) mod X ^ m`. -/
theorem bulkModTwo_X_pow_dvd_subst (m : ℕ) (w f g : PowerSeries R) (hw : constantCoeff w = 0)
    (h : (X : PowerSeries R) ^ m ∣ f - g) :
    (X : PowerSeries R) ^ m ∣ f.subst w - g.subst w := by
  have hs : HasSubst w := HasSubst.of_constantCoeff_zero' hw
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := PowerSeries.X_dvd_iff.mpr hw
  rw [← subst_sub hs, hc, subst_mul hs, subst_pow hs, subst_X hs, hd, mul_pow, mul_assoc]
  exact dvd_mul_right _ _

/-- Substituting a formal power series `w` without constant term does not change the constant
term: `f(w)(0) = f(0)`. -/
theorem bulkModTwo_constantCoeff_subst (w f : PowerSeries R) (hw : constantCoeff w = 0) :
    constantCoeff (f.subst w) = constantCoeff f := by
  have h := constantCoeff_subst_of_constantCoeff_zero (R := R) hw f
  rw [Algebra.algebraMap_self, RingHom.id_apply] at h
  exact h

/-- The constant term of a formal power series is compatible with a change of coefficients. -/
theorem bulkModTwo_constantCoeff_map {S : Type*} [CommRing S] (f : R →+* S)
    (g : PowerSeries R) : constantCoeff (PowerSeries.map f g) = f (constantCoeff g) := by
  rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    coeff_zero_eq_constantCoeff_apply]

/-- The substitution `f(z) ↦ f(z²)` commutes with a change of coefficients. -/
theorem bulkModTwo_map_subst_X_sq {S : Type*} [CommRing S] (f : R →+* S) (g : PowerSeries R) :
    PowerSeries.map f (g.subst (X ^ 2 : PowerSeries R)) =
      (PowerSeries.map f g).subst (X ^ 2 : PowerSeries S) := by
  rw [← expand_apply 2 two_ne_zero, ← expand_apply 2 two_ne_zero, map_expand]

/-- Formal power series over a ring of characteristic two form a ring of characteristic
two. -/
theorem bulkModTwo_charP [CharP R 2] : CharP (PowerSeries R) 2 :=
  charP_of_injective_algebraMap (PowerSeries.C_injective (R := R)) 2

/-- In characteristic two, `(1 + X)² = 1 + X²` for formal power series. -/
theorem bulkModTwo_one_add_X_sq [CharP R 2] :
    ((1 : PowerSeries R) + X) ^ 2 = 1 + X ^ 2 := by
  have : CharP (PowerSeries R) 2 := bulkModTwo_charP
  rw [CharTwo.add_sq, one_pow]

end General

/-! ### The series `z / (1 + z²)` over a field -/

section Field

variable {K : Type*} [Field K]

/-- Over a field, `(1 + X²) (1 + X²)⁻¹ = 1` in the ring of formal power series. -/
theorem bulkModTwo_one_add_X_sq_mul_inv :
    (1 + X ^ 2 : PowerSeries K) * (1 + X ^ 2 : PowerSeries K)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

/-- The series `w = X (1 + X²)⁻¹` satisfies `(1 + X²) w = X`. -/
theorem bulkModTwo_ratio_mul :
    (1 + X ^ 2 : PowerSeries K) * (X * (1 + X ^ 2 : PowerSeries K)⁻¹) = X := by
  rw [mul_left_comm, bulkModTwo_one_add_X_sq_mul_inv, mul_one]

/-- The series `w = X (1 + X²)⁻¹` has no constant term. -/
theorem bulkModTwo_constantCoeff_ratio :
    constantCoeff (X * (1 + X ^ 2 : PowerSeries K)⁻¹) = 0 := by
  simp

/-- The inverse of `1 + X²` over a field is the inverse `PowerSeries.invOfUnit (1 + X²) 1`
defined over any ring. -/
theorem bulkModTwo_inv_eq_invOfUnit :
    (1 + X ^ 2 : PowerSeries K)⁻¹ = PowerSeries.invOfUnit (1 + X ^ 2 : PowerSeries K) 1 :=
  (PowerSeries.invOfUnit_eq' _ 1 (by simp)).symm

end Field

/-! ### The field with two elements -/

/-- Over the field with two elements, `f(z²) = f(z)²`, in terms of `PowerSeries.expand`. -/
theorem bulkModTwo_expand_two (f : PowerSeries (ZMod 2)) :
    PowerSeries.expand 2 two_ne_zero f = f ^ 2 := by
  have h := FiniteField.PowerSeries.expand_card (K := ZMod 2) f
  rw [expand_apply] at h
  rw [ZMod.card] at h
  rw [expand_apply]
  exact h

/-- Over the field with two elements, `f(z²) = f(z)²`. -/
theorem bulkModTwo_subst_X_sq (f : PowerSeries (ZMod 2)) :
    f.subst (X ^ 2 : PowerSeries (ZMod 2)) = f ^ 2 := by
  rw [← expand_apply 2 two_ne_zero, bulkModTwo_expand_two]

/-- Over the field with two elements, `f(z⁴) = f(z²)²`. -/
theorem bulkModTwo_subst_X_pow_four (f : PowerSeries (ZMod 2)) :
    f.subst (X ^ 4 : PowerSeries (ZMod 2)) = (f.subst (X ^ 2 : PowerSeries (ZMod 2))) ^ 2 := by
  have h2 : HasSubst (X ^ 2 : PowerSeries (ZMod 2)) := HasSubst.X_pow two_ne_zero
  rw [← bulkModTwo_subst_X_sq (f.subst (X ^ 2 : PowerSeries (ZMod 2))),
    subst_comp_subst_apply h2 h2, subst_pow h2, subst_X h2, ← pow_mul]

/-- Over the field with two elements, the coefficient of `z ^ (2 n)` in `f(z)²` is the
coefficient of `z ^ n` in `f`. -/
theorem bulkModTwo_coeff_two_mul_sq (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff (2 * n) (f ^ 2) = coeff n f := by
  rw [← bulkModTwo_expand_two, coeff_expand_mul]

/-- Over the field with two elements, the coefficients of odd index of a square vanish. -/
theorem bulkModTwo_coeff_two_mul_add_one_sq (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff (2 * n + 1) (f ^ 2) = 0 := by
  rw [← bulkModTwo_expand_two, coeff_expand_of_not_dvd]
  omega

/-- Over the field with two elements a series in `z²` is a square: if the coefficients of
even index of `g` are those of `f` and the coefficients of odd index of `g` vanish, then
`g = f²`. -/
theorem bulkModTwo_eq_sq_of_coeff (g f : PowerSeries (ZMod 2))
    (heven : ∀ n, coeff (2 * n) g = coeff n f) (hodd : ∀ n, coeff (2 * n + 1) g = 0) :
    g = f ^ 2 := by
  ext n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [heven, bulkModTwo_coeff_two_mul_sq]
  · rw [hodd, bulkModTwo_coeff_two_mul_add_one_sq]

/-- Squaring is injective on formal power series over the field with two elements. -/
theorem bulkModTwo_sq_injective (a b : PowerSeries (ZMod 2)) (h : a ^ 2 = b ^ 2) : a = b := by
  have : CharP (PowerSeries (ZMod 2)) 2 := bulkModTwo_charP
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h1
  · exact h1
  · rw [h1, CharTwo.neg_eq]

end Ising3D
