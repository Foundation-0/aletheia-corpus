import Ising.Shared.Foundations.Prelude

/-!
# Stage ExAE: coefficients of logarithmic derivatives of formal units (generic algebra)

Generic lemmas used in the proof of the divisibility `(1 - y)^n ∣ C_n` of Theorem ons:height of
`cubic_ising_onsager.tex` (tex 3910-3916: "The same divisibility holds for
`[s^n](-s ∂_s W_L / W_L)`, by formal multiplication and inversion of the constant term one").
A logarithmic derivative `D = -X G'/G` is encoded without division by `D G = -X G'`.

* `exAE_ld_coeff_X_mul_derivative`: `[X^n] (X F') = n [X^n] F`;
* `exAE_ld_derivative_map`: differentiation commutes with a change of coefficients;
* `exAE_ld_dvd`: if `G` has constant coefficient `1` and `a^k ∣ [X^k] G` for all `k`, then
  `a^n ∣ [X^n] D` for every `D` with `D G = -X G'`;
* `exAE_ld_natDegree`: for series over a polynomial ring, if `Q` has constant coefficient `1`
  and `deg [X^k] Q ≤ c k` for all `k`, then `deg [X^m] ρ ≤ c m` for every `ρ` with `ρ Q = X Q'`.
-/

set_option autoImplicit false

namespace Ising3D

open PowerSeries

/-- `[X^n] (X F') = n [X^n] F`. -/
theorem exAE_ld_coeff_X_mul_derivative {R : Type*} [CommRing R] (F : PowerSeries R) (n : ℕ) :
    coeff n (X * d⁄dX F) = (n : R) * coeff n F := by
  cases n with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

/-- Differentiation of power series commutes with a change of coefficients. -/
theorem exAE_ld_derivative_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (F : PowerSeries R) : d⁄dX (F.map f) = (d⁄dX F).map f := by
  ext n
  simp [coeff_derivative, coeff_map]

/-- **Divisibility of the coefficients of a logarithmic derivative.** If `G` has constant
coefficient `1` and `a^k ∣ [X^k] G` for all `k` (so `G(X) = H(aX)`), and `D G = -X G'`, then
`a^n ∣ [X^n] D` for all `n`. -/
theorem exAE_ld_dvd {R : Type*} [CommRing R] (a : R) (G D : PowerSeries R)
    (hG0 : constantCoeff G = 1) (hG : ∀ k, a ^ k ∣ coeff k G)
    (hD : D * G = -(X * d⁄dX G)) (n : ℕ) : a ^ n ∣ coeff n D := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := congrArg (coeff n) hD
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      map_neg, exAE_ld_coeff_X_mul_derivative] at h
    simp only [Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hG0, mul_one] at h
    have hn : coeff n D = -((n : R) * coeff n G) -
        ∑ i ∈ Finset.range n, coeff i D * coeff (n - i) G := by
      linear_combination h
    rw [hn]
    refine dvd_sub (dvd_neg.2 (Dvd.dvd.mul_left (hG n) _)) (Finset.dvd_sum fun i hi ↦ ?_)
    have hi2 := Finset.mem_range.1 hi
    have h2 := mul_dvd_mul (ih i hi2) (hG (n - i))
    rwa [← pow_add, Nat.add_sub_cancel' hi2.le] at h2

/-- **Degrees of the coefficients of a logarithmic derivative.** For power series over a
polynomial ring: if `Q` has constant coefficient `1` and `deg [X^k] Q ≤ c k` for all `k`, and
`ρ Q = X Q'`, then `deg [X^m] ρ ≤ c m` for all `m`. -/
theorem exAE_ld_natDegree {A : Type*} [CommRing A] (c : ℕ) (Q ρ : PowerSeries (Polynomial A))
    (hQ0 : constantCoeff Q = 1) (hQ : ∀ k, (coeff k Q).natDegree ≤ c * k)
    (hρ : ρ * Q = X * d⁄dX Q) (m : ℕ) : (coeff m ρ).natDegree ≤ c * m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h := congrArg (coeff m) hρ
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      exAE_ld_coeff_X_mul_derivative] at h
    simp only [Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hQ0, mul_one] at h
    have hm : coeff m ρ = (m : Polynomial A) * coeff m Q -
        ∑ i ∈ Finset.range m, coeff i ρ * coeff (m - i) Q := by
      linear_combination h
    rw [hm]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [← Polynomial.C_eq_natCast]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (hQ m)
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
      have hi2 := Finset.mem_range.1 hi
      refine Polynomial.natDegree_mul_le.trans ?_
      have h1 := ih i hi2
      have h2 := hQ (m - i)
      have h3 : c * i + c * (m - i) = c * m := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hi2.le]
      omega

end Ising3D
