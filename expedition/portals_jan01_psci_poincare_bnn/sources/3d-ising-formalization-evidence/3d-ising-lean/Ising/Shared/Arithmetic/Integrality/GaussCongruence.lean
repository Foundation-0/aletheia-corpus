import Ising.Shared.Foundations.Prelude

/-!
# Gauss congruences for the logarithmic derivative of an integral power series
-/

namespace Ising3D

open PowerSeries

/-- The Euler operator `θ = X · d/dX` multiplies the `n`-th coefficient by `n`. -/
theorem coeff_X_mul_derivative {R : Type*} [CommRing R] (g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative g) =
      (n : R) * PowerSeries.coeff n g := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

/-- The Euler operator `θ = X · d/dX` commutes with the `p`-expansion `g ↦ g(X ^ p)` up to a
factor `p`: `θ (g(X ^ p)) = p · (θ g)(X ^ p)`. -/
theorem X_mul_derivative_expand {R : Type*} [CommRing R] (p : ℕ) (hp : p ≠ 0)
    (g : PowerSeries R) :
    PowerSeries.X * PowerSeries.derivative (PowerSeries.expand p hp g) =
      (p : PowerSeries R) *
        PowerSeries.expand p hp (PowerSeries.X * PowerSeries.derivative g) := by
  ext n
  rw [coeff_X_mul_derivative, coeff_natCast_mul, coeff_expand, coeff_expand]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp), coeff_X_mul_derivative]
    push_cast
    ring
  · simp

/-- Frobenius congruence: for an integer power series `E` and a prime `p`, every coefficient of
`E ^ p - E(X ^ p)` is divisible by `p`. -/
theorem dvd_coeff_pow_sub_expand (E : PowerSeries ℤ) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (p : ℤ) ∣ PowerSeries.coeff k (E ^ p - PowerSeries.expand p hp.ne_zero E) := by
  have := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod p)),
    ← coeff_map, map_sub, map_pow, map_expand, ← map_frobenius_expand p hp.ne_zero,
    ZMod.frobenius_zmod, map_id, id, sub_self, map_zero]

/-- If `E ∈ 1 + t ℤ⟦t⟧` and `a = t E' / E`, then `a_{np} ≡ a_n (mod p)` for every prime `p`. -/
theorem gauss_congruence (E a : PowerSeries ℤ) (hE : PowerSeries.constantCoeff E = 1)
    (ha : a * E = PowerSeries.X * PowerSeries.derivative E) (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (p : ℤ) ∣ PowerSeries.coeff (n * p) a - PowerSeries.coeff n a := by
  have hp0 : p ≠ 0 := hp.ne_zero
  set U : PowerSeries ℤ := expand p hp0 E with hU
  choose H hH using fun k ↦ dvd_coeff_pow_sub_expand E p hp k
  set Hs : PowerSeries ℤ := PowerSeries.mk H with hHs
  have hEp : E ^ p = U + (p : PowerSeries ℤ) * Hs := by
    ext k
    rw [map_add, coeff_natCast_mul, coeff_mk, ← hH k, map_sub]
    ring
  have h1 : X * d⁄dX (E ^ p) = (p : PowerSeries ℤ) * a * E ^ p := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [derivative_pow, Nat.add_sub_cancel]
    calc X * (((q + 1 : ℕ) : PowerSeries ℤ) * E ^ q * d⁄dX E)
        = ((q + 1 : ℕ) : PowerSeries ℤ) * E ^ q * (X * d⁄dX E) := by ring
      _ = _ := by rw [← ha]; ring
  have h2 : X * d⁄dX U = (p : PowerSeries ℤ) * expand p hp0 a * U := by
    rw [hU, X_mul_derivative_expand, ← ha, map_mul]
    ring
  have h3 : X * d⁄dX ((p : PowerSeries ℤ) * Hs) = (p : PowerSeries ℤ) * (X * d⁄dX Hs) := by
    rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul]
    ring
  have hpne : (p : PowerSeries ℤ) ≠ 0 := by
    rw [← map_natCast (C (R := ℤ))]
    exact (map_ne_zero_iff _ C_injective).mpr (by exact_mod_cast hp0)
  have hkey : a * E ^ p - expand p hp0 a * U = X * d⁄dX Hs := by
    apply mul_left_cancel₀ hpne
    have := congrArg (fun f ↦ X * d⁄dX f) hEp
    simp only [map_add, mul_add, h1, h2, h3] at this
    linear_combination this
  set W : PowerSeries ℤ := invOfUnit E 1
  have hW : E * W = 1 := mul_invOfUnit E 1 (by simp [hE])
  set V : PowerSeries ℤ := expand p hp0 W with hV
  have hUV : U * V = 1 := by rw [hU, hV, ← map_mul, hW, map_one]
  have hθV : X * d⁄dX V = (p : PowerSeries ℤ) * expand p hp0 (X * d⁄dX W) :=
    X_mul_derivative_expand p hp0 W
  have hVH : X * d⁄dX (V * Hs) = V * (X * d⁄dX Hs) + Hs * (X * d⁄dX V) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hmain : a - expand p hp0 a = X * d⁄dX (V * Hs) -
      (p : PowerSeries ℤ) * (Hs * expand p hp0 (X * d⁄dX W) + a * Hs * V) := by
    rw [hVH, hθV, ← hkey, hEp]
    linear_combination (expand p hp0 a - a) * hUV
  have hc := congrArg (PowerSeries.coeff (p * n)) hmain
  rw [map_sub, map_sub, coeff_expand_mul, coeff_X_mul_derivative, coeff_natCast_mul] at hc
  rw [mul_comm n p, hc, Nat.cast_mul]
  exact dvd_sub ((dvd_mul_right _ _).mul_right _) (dvd_mul_right _ _)

end Ising3D
