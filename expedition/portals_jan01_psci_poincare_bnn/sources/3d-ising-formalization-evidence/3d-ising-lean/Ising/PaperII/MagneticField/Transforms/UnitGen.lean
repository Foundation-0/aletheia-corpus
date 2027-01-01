import Ising.PaperII.Moments.Heights.Cluster

/-!
# Stage ExAI (second part): integer powers of units of a power series ring and the Bezout
# argument (generic algebra)

Generic part of the proof of the integral unit of `cubic_ising_onsager.tex`, appendix "Integer
product factors and convergence" (tex l.3948-3953): "Choose two consecutive such sizes and
integers `u₁, u₂` with `u₁ L³ + u₂ (L+1)³ = 1`. Modulo `s^{R+1}` this gives
`exp(-Σ_{n ≤ R} B_n s^n / n) = Ĝ_L^{u₁} Ĝ_{L+1}^{u₂}`. The right side is integral, including for
negative powers, since both factors have constant term one."

Logarithmic derivatives are taken in the division-free form `exAE_cl_IsLogDeriv U E`, i.e.
`X · U' = U · E` (stage ExAE).

* `exAI_ug_zpow U u`: the integer power `U^u` of a power series with constant term `1`
  (`(U⁻¹)^{-u}` for `u < 0`); constant term, base change, logarithmic derivative `u · E`;
* `exAI_ug_rescale`: the logarithmic derivative of `U(a X)` is `E(a X)`;
* `exAI_ug_coeff_log`: `n [X^n] log U = [X^n] E`;
* `exAI_ug_pow_eq`: if `[X^n] E = -N B_n` for `1 ≤ n ≤ r`, then
  `U ≡ exp(-Σ B_n X^n / n)^N mod X^{r+1}`;
* `exAI_ug_bezout`: if `[X^n] E_i = -N_i B_n` for `1 ≤ n ≤ r`, `i = 1, 2`, and
  `u₁ N₁ + u₂ N₂ = 1`, then `U₁^{u₁} U₂^{u₂} ≡ exp(-Σ B_n X^n / n) mod X^{r+1}`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries

/-- The integer power `U^u` of a power series `U` with constant term `1`: `U^u` for `u ≥ 0` and
`(U⁻¹)^{-u}` for `u < 0`, where `U⁻¹ = invOfUnit U 1`. -/
def exAI_ug_zpow {R : Type*} [CommRing R] (U : PowerSeries R) (u : ℤ) : PowerSeries R :=
  if 0 ≤ u then U ^ u.toNat else invOfUnit U 1 ^ (-u).toNat

/-- The integer power of a series with constant term `1` has constant term `1`. -/
theorem exAI_ug_zpow_constantCoeff {R : Type*} [CommRing R] (U : PowerSeries R)
    (hU : constantCoeff U = 1) (u : ℤ) : constantCoeff (exAI_ug_zpow U u) = 1 := by
  unfold exAI_ug_zpow
  split_ifs
  · rw [map_pow, hU, one_pow]
  · rw [map_pow, constantCoeff_invOfUnit, inv_one, Units.val_one, one_pow]

/-- Integer powers commute with a change of coefficients. -/
theorem exAI_ug_zpow_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (U : PowerSeries R) (hU : constantCoeff U = 1) (u : ℤ) :
    (exAI_ug_zpow U u).map f = exAI_ug_zpow (U.map f) u := by
  have hinv : U * invOfUnit U 1 = 1 := mul_invOfUnit U 1 (by rw [hU, Units.val_one])
  have hU2 : constantCoeff (U.map f) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hU,
      map_one]
  have hinv2 : U.map f * invOfUnit (U.map f) 1 = 1 :=
    mul_invOfUnit _ 1 (by rw [hU2, Units.val_one])
  have h1 : U.map f * (invOfUnit U 1).map f = 1 := by rw [← map_mul, hinv, map_one]
  have hmap : (invOfUnit U 1).map f = invOfUnit (U.map f) 1 := by
    calc (invOfUnit U 1).map f
        = (invOfUnit U 1).map f * (U.map f * invOfUnit (U.map f) 1) := by rw [hinv2, mul_one]
      _ = U.map f * (invOfUnit U 1).map f * invOfUnit (U.map f) 1 := by ring
      _ = invOfUnit (U.map f) 1 := by rw [h1, one_mul]
  unfold exAI_ug_zpow
  split_ifs
  · rw [map_pow]
  · rw [map_pow, hmap]

/-- Natural powers (auxiliary form of `exAI_ug_pow_logDeriv`, placed before the integer powers):
if `X U' = U E`, then `X (U^N)' = U^N · (N E)`, by induction on `N`. -/
theorem exAI_ug_natPow_logDeriv {R : Type*} [CommRing R] (U E : PowerSeries R)
    (hE : exAE_cl_IsLogDeriv U E) (N : ℕ) :
    exAE_cl_IsLogDeriv (U ^ N) ((N : PowerSeries R) * E) := by
  induction N with
  | zero => simpa using exAE_cl_logDeriv_one (R := R)
  | succ N ih =>
    have e : ((N + 1 : ℕ) : PowerSeries R) * E = (N : PowerSeries R) * E + E := by
      push_cast
      ring
    rw [pow_succ, e]
    exact exAE_cl_logDeriv_mul ih hE

/-- The logarithmic derivative of the integer power `U^u` is `u` times that of `U`. -/
theorem exAI_ug_zpow_logDeriv {R : Type*} [CommRing R] (U E : PowerSeries R)
    (hU : constantCoeff U = 1) (hE : exAE_cl_IsLogDeriv U E) (u : ℤ) :
    exAE_cl_IsLogDeriv (exAI_ug_zpow U u) ((u : PowerSeries R) * E) := by
  have hinv : U * invOfUnit U 1 = 1 := mul_invOfUnit U 1 (by rw [hU, Units.val_one])
  unfold exAI_ug_zpow
  by_cases h : 0 ≤ u
  · simp only [h, ↓reduceIte]
    have e : (u : PowerSeries R) = (u.toNat : PowerSeries R) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    rw [e]
    exact exAI_ug_natPow_logDeriv U E hE u.toNat
  · simp only [h, ↓reduceIte]
    have e : (u : PowerSeries R) * E = ((-u).toNat : PowerSeries R) * (-E) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
      ring
    rw [e]
    exact exAI_ug_natPow_logDeriv _ _ (exAE_cl_logDeriv_inv hinv hE) (-u).toNat

/-- The logarithmic derivative of the natural power `U^N` is `N` times that of `U`. -/
theorem exAI_ug_pow_logDeriv {R : Type*} [CommRing R] (U E : PowerSeries R)
    (hE : exAE_cl_IsLogDeriv U E) (N : ℕ) :
    exAE_cl_IsLogDeriv (U ^ N) ((N : PowerSeries R) * E) := by
  exact exAI_ug_natPow_logDeriv U E hE N

/-- Rescaling the variable: if `X U' = U E`, then `V = U(a X)` satisfies `X V' = V · E(a X)`. -/
theorem exAI_ug_rescale {R : Type*} [CommRing R] (a : R) (U E : PowerSeries R)
    (hE : exAE_cl_IsLogDeriv U E) :
    exAE_cl_IsLogDeriv (rescale a U) (rescale a E) := by
  unfold exAE_cl_IsLogDeriv at *
  rw [← map_mul, ← hE]
  ext n
  rw [exAE_cl_coeff_X_mul_derivative, coeff_rescale, coeff_rescale,
    exAE_cl_coeff_X_mul_derivative]
  ring

/-- A logarithmic derivative of a series with constant term `1` is unique. -/
theorem exAI_ug_logDeriv_unique {R : Type*} [CommRing R] (U E F : PowerSeries R)
    (hU : constantCoeff U = 1) (hE : exAE_cl_IsLogDeriv U E) (hF : exAE_cl_IsLogDeriv U F) :
    E = F := by
  have hinv : invOfUnit U 1 * U = 1 := invOfUnit_mul U 1 (by rw [hU, Units.val_one])
  unfold exAE_cl_IsLogDeriv at *
  have h : U * E = U * F := by rw [← hE, ← hF]
  calc E = invOfUnit U 1 * U * E := by rw [hinv, one_mul]
    _ = invOfUnit U 1 * (U * F) := by rw [mul_assoc, h]
    _ = F := by rw [← mul_assoc, hinv, one_mul]

/-- Over a `ℚ`-algebra, the logarithmic derivative of `U` is `X (log U)'`:
`n [X^n] log U = [X^n] E`. -/
theorem exAI_ug_coeff_log {R : Type*} [CommRing R] [Algebra ℚ R] (U E : PowerSeries R)
    (hU : constantCoeff U = 1) (hE : exAE_cl_IsLogDeriv U E) (n : ℕ) :
    (n : R) * coeff n ((log R).subst (U - 1) : PowerSeries R) = coeff n E := by
  have h := cubAG_nw_deriv_log_mul U hU
  have h1 : exAE_cl_IsLogDeriv U (X * d⁄dX ((log R).subst (U - 1) : PowerSeries R)) := by
    unfold exAE_cl_IsLogDeriv
    rw [← h]
    ring
  rw [← exAI_ug_logDeriv_unique U _ _ hU h1 hE, exAE_cl_coeff_X_mul_derivative]

/-- The logarithmic derivative of `exp(-Σ_{n ≥ 1} B_n X^n / n)` is `-Σ_{n ≥ 1} B_n X^n`. -/
theorem exAI_ug_expNeg_logDeriv {R : Type*} [CommRing R] [Algebra ℚ R] (B : ℕ → R) :
    exAE_cl_IsLogDeriv (exAA_expNeg B)
      (-(PowerSeries.mk fun n ↦ if n = 0 then 0 else B n)) := by
  unfold exAE_cl_IsLogDeriv
  rw [exAA_expNeg_derivative, mul_neg]

/-- The logarithmic derivative of a series with constant term `1` has no constant term: the
coefficient of `X^0` in `X U' = U E` reads `0 = [X^0] E`. -/
theorem exAI_ug_logDeriv_coeff_zero {R : Type*} [CommRing R] (U E : PowerSeries R)
    (hU : constantCoeff U = 1) (hE : exAE_cl_IsLogDeriv U E) : coeff 0 E = 0 := by
  have h := congrArg (coeff 0) hE
  rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff_apply, map_mul, hU, one_mul] at h
  rw [coeff_zero_eq_constantCoeff_apply, ← h]

/-- **Powers.** Over a `ℚ`-algebra, let `U` have constant term `1` and logarithmic derivative
`E` with `[X^n] E = -N B_n` for `1 ≤ n ≤ r`. Then
`U ≡ exp(-Σ_n B_n X^n / n)^N` modulo `X^{r+1}`. -/
theorem exAI_ug_pow_eq {R : Type*} [CommRing R] [Algebra ℚ R] (U E : PowerSeries R)
    (B : ℕ → R) (N r : ℕ) (hU : constantCoeff U = 1) (hE : exAE_cl_IsLogDeriv U E)
    (hB : ∀ n, 1 ≤ n → n ≤ r → coeff n E = -((N : R) * B n)) :
    ∀ k ≤ r, coeff k U = coeff k (exAA_expNeg B ^ N) := by
  refine exAE_cl_trunc_unique U (exAA_expNeg B ^ N) E _ r hU
    (by rw [map_pow, exAA_expNeg_constantCoeff, one_pow]) hE
    (exAI_ug_pow_logDeriv _ _ (exAI_ug_expNeg_logDeriv B) N) ?_
  intro k hk
  rw [← map_natCast (C (R := R)) N, coeff_C_mul, map_neg, coeff_mk]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [exAI_ug_logDeriv_coeff_zero U E hU hE]
    simp
  · have hk1 : k ≠ 0 := by omega
    simp only [hk1, ↓reduceIte]
    rw [hB k hk0 hk]
    ring

/-- **The Bezout argument (tex l.3951-3953).** Over a `ℚ`-algebra, let `U₁`, `U₂` have constant
term `1` and logarithmic derivatives `E₁`, `E₂` with `[X^n] E_i = -N_i B_n` for `1 ≤ n ≤ r`,
and let `u₁ N₁ + u₂ N₂ = 1` with integers `u₁`, `u₂`. Then
`U₁^{u₁} U₂^{u₂} ≡ exp(-Σ_n B_n X^n / n)` modulo `X^{r+1}`. -/
theorem exAI_ug_bezout {R : Type*} [CommRing R] [Algebra ℚ R] (U₁ U₂ E₁ E₂ : PowerSeries R)
    (B : ℕ → R) (N₁ N₂ r : ℕ) (u₁ u₂ : ℤ) (hu : u₁ * N₁ + u₂ * N₂ = 1)
    (hU₁ : constantCoeff U₁ = 1) (hU₂ : constantCoeff U₂ = 1)
    (hE₁ : exAE_cl_IsLogDeriv U₁ E₁) (hE₂ : exAE_cl_IsLogDeriv U₂ E₂)
    (hB₁ : ∀ n, 1 ≤ n → n ≤ r → coeff n E₁ = -((N₁ : R) * B n))
    (hB₂ : ∀ n, 1 ≤ n → n ≤ r → coeff n E₂ = -((N₂ : R) * B n)) :
    ∀ k ≤ r, coeff k (exAI_ug_zpow U₁ u₁ * exAI_ug_zpow U₂ u₂) = coeff k (exAA_expNeg B) := by
  have hu2 : (u₁ : R) * (N₁ : R) + (u₂ : R) * (N₂ : R) = 1 := by
    have h := congrArg (Int.cast : ℤ → R) hu
    push_cast at h
    exact h
  refine exAE_cl_trunc_unique _ (exAA_expNeg B)
    ((u₁ : PowerSeries R) * E₁ + (u₂ : PowerSeries R) * E₂) _ r ?_
    (exAA_expNeg_constantCoeff B)
    (exAE_cl_logDeriv_mul (exAI_ug_zpow_logDeriv U₁ E₁ hU₁ hE₁ u₁)
      (exAI_ug_zpow_logDeriv U₂ E₂ hU₂ hE₂ u₂)) (exAI_ug_expNeg_logDeriv B) ?_
  · rw [map_mul, exAI_ug_zpow_constantCoeff U₁ hU₁, exAI_ug_zpow_constantCoeff U₂ hU₂, one_mul]
  intro k hk
  rw [map_add, ← map_intCast (C (R := R)) u₁, ← map_intCast (C (R := R)) u₂, coeff_C_mul,
    coeff_C_mul, map_neg, coeff_mk]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [exAI_ug_logDeriv_coeff_zero U₁ E₁ hU₁ hE₁, exAI_ug_logDeriv_coeff_zero U₂ E₂ hU₂ hE₂]
    simp
  · have hk1 : k ≠ 0 := by omega
    simp only [hk1, ↓reduceIte]
    rw [hB₁ k hk0 hk, hB₂ k hk0 hk]
    linear_combination (-B k) * hu2

end

end Ising3D
