import Ising.Shared.Foundations.Prelude

/-!
# Logarithmic-derivative equations for formal power series

A power series `G` solves the logarithmic-derivative equation with datum `V` when
`t · G' = -V · G`; when `V` has no constant term and the ring is a `ℚ`-algebra this says
`G = G(0) · exp (-∫ V / t)`. This file collects the formal facts used for the lattice return
product `Φ` and for `det (1 - tA)`:

* `cubicPhi_coeff_X_mul_derivative`: `[t ^ n] (t · G') = n · [t ^ n] G`;
* `cubicPhi_logDeriv_congr`: over a domain of characteristic zero, two solutions with the same
  constant coefficient whose data agree below order `L` (and have no constant term) agree
  below order `L`;
* `cubicPhi_logDeriv_unique`: the case of equal data, i.e. uniqueness of the solution;
* `cubicPhi_logDeriv_pow`: `G ^ N` solves the equation with datum `N · V`;
* `cubicPhi_map_derivative`: the derivative commutes with a change of coefficients;
* `cubicPhi_coeff_int_of_mul`: a rational series whose product with an integral series of
  constant coefficient `1` is integral below order `L` is itself integral below order `L`.
-/

open PowerSeries

namespace Ising3D

/-- The coefficients of `t · G'`: `[t ^ n] (t · G') = n · [t ^ n] G`. -/
theorem cubicPhi_coeff_X_mul_derivative {R : Type*} [CommSemiring R] (G : PowerSeries R)
    (n : ℕ) : coeff n (X * derivative G) = (n : R) * coeff n G := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

/-- **Solutions of logarithmic-derivative equations are determined by their data, order by
order**: over a domain of characteristic zero, if `t G' = -V G` and `t H' = -W H`, the data `V`
and `W` have no constant term and agree below order `L`, and `G(0) = H(0)`, then `G` and `H`
agree below order `L`. -/
theorem cubicPhi_logDeriv_congr {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (L : ℕ)
    {V W G H : PowerSeries R} (hV : constantCoeff V = 0) (hW : constantCoeff W = 0)
    (hVW : ∀ m < L, coeff m V = coeff m W)
    (hG : X * derivative G = -V * G) (hH : X * derivative H = -W * H)
    (h0 : constantCoeff G = constantCoeff H) : ∀ n < L, coeff n G = coeff n H := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simpa using h0
    · have h1 := congrArg (coeff n) hG
      have h2 := congrArg (coeff n) hH
      rw [cubicPhi_coeff_X_mul_derivative, neg_mul, map_neg, coeff_mul] at h1 h2
      have h3 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 V * coeff p.2 G =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 W * coeff p.2 H := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        rcases Nat.eq_zero_or_pos p.1 with h | h
        · rw [h, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hV, hW,
            zero_mul, zero_mul]
        · rw [hVW p.1 (by omega), ih p.2 (by omega) (by omega)]
      rw [h3, ← h2] at h1
      exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hpos.ne') h1

/-- **Uniqueness for a logarithmic-derivative equation**: over a domain of characteristic zero,
two solutions of `t G' = -V G` (`V` without constant term) with the same constant coefficient
are equal. -/
theorem cubicPhi_logDeriv_unique {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {V G H : PowerSeries R} (hV : constantCoeff V = 0)
    (hG : X * derivative G = -V * G) (hH : X * derivative H = -V * H)
    (h0 : constantCoeff G = constantCoeff H) : G = H := by
  ext n
  exact cubicPhi_logDeriv_congr (n + 1) hV hV (fun _ _ ↦ rfl) hG hH h0 n (Nat.lt_succ_self n)

/-- **Powers of a solution**: if `t G' = -V G` then `t (G ^ N)' = -(N V) G ^ N`. -/
theorem cubicPhi_logDeriv_pow {R : Type*} [CommRing R] {V G : PowerSeries R}
    (hG : X * derivative G = -V * G) (N : ℕ) :
    X * derivative (G ^ N) = -((N : PowerSeries R) * V) * G ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination G ^ N * hG + G * ih

/-- The derivative of power series commutes with a change of coefficients. -/
theorem cubicPhi_map_derivative {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : PowerSeries R) : map f (derivative p) = derivative (map f p) := by
  ext n
  simp [coeff_derivative]

/-- **Integrality by division**: let `F` be a rational power series and `E`, `P` integral ones
with `E(0) = 1`. If `F · E` and `P` agree below order `L`, then the coefficients of `F` below
order `L` are integers. -/
theorem cubicPhi_coeff_int_of_mul (L : ℕ) (F : PowerSeries ℚ) (E P : PowerSeries ℤ)
    (hE : constantCoeff E = 1)
    (h : (X : PowerSeries ℚ) ^ L ∣ F * map (Int.castRingHom ℚ) E - map (Int.castRingHom ℚ) P) :
    ∀ n < L, ∃ z : ℤ, coeff n F = z := by
  obtain ⟨E', hE'⟩ : ∃ E' : PowerSeries ℤ, E * E' = 1 := by
    have hu : IsUnit E := isUnit_iff_constantCoeff.2 (by rw [hE]; exact isUnit_one)
    exact hu.exists_right_inv
  have h1 : (X : PowerSeries ℚ) ^ L ∣ F - map (Int.castRingHom ℚ) (P * E') := by
    have h2 := Dvd.dvd.mul_right h (map (Int.castRingHom ℚ) E')
    have h3 : (F * map (Int.castRingHom ℚ) E - map (Int.castRingHom ℚ) P) *
        map (Int.castRingHom ℚ) E' = F - map (Int.castRingHom ℚ) (P * E') := by
      have h4 : map (Int.castRingHom ℚ) E * map (Int.castRingHom ℚ) E' = 1 := by
        rw [← map_mul, hE', map_one]
      rw [map_mul]
      linear_combination F * h4
    rwa [h3] at h2
  intro n hn
  refine ⟨coeff n (P * E'), ?_⟩
  have h5 := X_pow_dvd_iff.1 h1 n hn
  rw [map_sub, sub_eq_zero] at h5
  rw [h5, coeff_map]
  rfl

end Ising3D
