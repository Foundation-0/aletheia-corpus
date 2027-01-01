import Ising.PaperII.Moments.Heights.Cluster
import Ising.PaperII.Moments.Heights.Height
import Ising.PaperII.Moments.Transforms.Euler
import Ising.PaperII.Moments.Transforms.Unit
import Ising.PaperII.Moments.Transforms.Dvd

/-!
# Stage ExAE: the integral unit `exp(-Σ B_n s^n / n)`

Section "Integer product factors and convergence" of `cubic_ising_onsager.tex` (tex 3948-3953,
inventory entry J108): "the unit on the left is integral to all orders", where the unit is
`exp(-Σ_{n ≥ 1} B_n(y) s^n / n) ∈ ℚ[y]⟦s⟧`.

The paper obtains it from the finite bridge on two tori of coprime volumes (Bezout). The formal
proof uses three steps.

1. `exp(-Σ q_m ζ^m / m)` is integral (`exAE_expq_integral`, cluster product).
2. With the Catalan series `ζ(ξ)`, `exp(-Σ C_n ξ^n / n) = exp(-Σ q_m ζ(ξ)^m / m) / (1 + ζ(ξ))`
   (`exAE_un_catalan_transform`: Euler transport and the definition (ons:moment-poly) of `C_n`);
   the right side is integral because `ζ` has integer coefficients (`exAE_exp_C_integral`).
3. `C_n = (1 - y)^n B_n` gives `exp(-Σ C_n ξ^n / n) = U((1 - y) ξ)` with
   `U(s) = exp(-Σ B_n s^n / n)` (`exAE_un_rescale`), so the coefficient of `s^n` in `U` is an
   integer polynomial divided by `(1 - y)^n`, hence an integer polynomial by Gauss
   (`exAA_gauss`): `exAE_exp_integral`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries

/-- `exp(-Σ_{n ≥ 1} B_n X^n / n)` depends only on the `B_n` with `n ≥ 1`. -/
theorem exAE_un_expNeg_congr {R : Type*} [CommRing R] [Algebra ℚ R] (B Bt : ℕ → R)
    (h : ∀ n : ℕ, 1 ≤ n → B n = Bt n) : exAA_expNeg B = exAA_expNeg Bt := by
  rw [exAA_expNeg, exAA_expNeg]
  congr 3
  funext n
  split_ifs with hn
  · rfl
  · rw [h n (by omega)]

/-- **Rescaling.** `exp(-Σ a^n B_n X^n / n)` is `exp(-Σ B_n X^n / n)` with `X` replaced by
`a X`. -/
theorem exAE_un_rescale {R : Type*} [CommRing R] [Algebra ℚ R] (a : R) (B : ℕ → R) :
    exAA_expNeg (fun n ↦ a ^ n * B n) = rescale a (exAA_expNeg B) := by
  symm
  refine exAA_expNeg_unique _ _ ?_ ?_
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, exAA_expNeg_constantCoeff]
  · have hd : X * d⁄dX (rescale a (exAA_expNeg B)) =
        rescale a (X * d⁄dX (exAA_expNeg B)) := by
      ext n
      rw [exAE_ld_coeff_X_mul_derivative, coeff_rescale, coeff_rescale,
        exAE_ld_coeff_X_mul_derivative]
      ring
    rw [hd, exAA_expNeg_derivative, map_neg, map_mul, rescale_mk]
    congr 3
    funext n
    split_ifs with hn
    · rw [mul_zero]
    · rfl

/-- **The Catalan transform of the unit.** For a sequence `q` in a `ℚ`-algebra, with the Catalan
series `ζ(ξ)` and `J = 1/(1 + ζ)`:
`exp(-Σ q_m ζ(ξ)^m / m) / (1 + ζ(ξ)) = exp(-Σ C_n ξ^n / n)`, where
`C_n = ½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m) q_m`. -/
theorem exAE_un_catalan_transform {R : Type*} [CommRing R] [Algebra ℚ R] (q : ℕ → R)
    (J : PowerSeries R) (hJ : (1 + exAA_catR R) * J = 1) :
    (exAA_expNeg q).subst (exAA_catR R) * J =
      exAA_expNeg (fun n ↦ ((n.centralBinom / 2 : ℕ) : R) +
        ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : R) * q m) := by
  set cat : PowerSeries R := exAA_catR R with hcat
  have hs : HasSubst cat := exAA_catR_hasSubst R
  set V : PowerSeries R := exAA_expNeg q with hV
  set S : PowerSeries R := V.subst cat with hS
  set Mq : PowerSeries R := PowerSeries.mk fun m ↦ if m = 0 then 0 else q m with hMq
  set MS : PowerSeries R := Mq.subst cat with hMS
  set Y : PowerSeries R := S * J with hY
  have hI : (1 - cat) * exAA_catInvR R = 1 := exAA_catInvR_mul R
  have hSY : S = Y * (1 + cat) := by
    rw [hY]
    linear_combination (-S) * hJ
  -- Euler transport
  have hE : X * d⁄dX S * (1 - cat) = (1 + cat) * (-(S * MS)) := by
    have h := exAA_euler_transport V
    rw [exAA_expNeg_derivative q, ← coe_substAlgHom hs, map_neg, map_mul, coe_substAlgHom hs]
      at h
    exact h
  have hdS : d⁄dX S = d⁄dX Y * (1 + cat) + Y * d⁄dX cat := by
    conv_lhs => rw [hSY]
    rw [Derivation.leibniz, map_add, Derivation.map_one_eq_zero]
    simp only [smul_eq_mul]
    ring
  have hc : X * d⁄dX cat * (1 - cat) = cat * (1 + cat) := exAA_cat_derivative R
  rw [hdS] at hE
  have hA : (X * d⁄dX Y * (1 - cat) + Y * cat + (1 + cat) * Y * MS) * (1 + cat) = 0 := by
    rw [hSY] at hE
    linear_combination hE - Y * hc
  have hB : X * d⁄dX Y * (1 - cat) + Y * cat + (1 + cat) * Y * MS = 0 := by
    linear_combination J * hA -
      (X * d⁄dX Y * (1 - cat) + Y * cat + (1 + cat) * Y * MS) * hJ
  have hODE : X * d⁄dX Y =
      -(Y * (cat * exAA_catInvR R + (1 + cat) * exAA_catInvR R * MS)) := by
    linear_combination exAA_catInvR R * hB - (X * d⁄dX Y) * hI
  -- constant coefficients
  have hcat0 : constantCoeff cat = 0 := exAA_catR_constantCoeff R
  have hJ0 : constantCoeff J = 1 := by
    have h := congrArg constantCoeff hJ
    rwa [map_mul, map_add, map_one, hcat0, add_zero, one_mul] at h
  have hS0 : constantCoeff S = 1 := by
    rw [hS, ← coeff_zero_eq_constantCoeff_apply, exAA_coeff_subst cat V hcat0 0 0 le_rfl]
    simp [hV, exAA_expNeg_constantCoeff]
  have hMS0 : constantCoeff MS = 0 := by
    rw [hMS, ← coeff_zero_eq_constantCoeff_apply, exAA_coeff_subst cat Mq hcat0 0 0 le_rfl]
    simp [hMq]
  have hY0 : constantCoeff Y = 1 := by
    rw [hY, map_mul, hS0, hJ0, one_mul]
  -- identify the logarithmic derivative
  have hT : cat * exAA_catInvR R + (1 + cat) * exAA_catInvR R * MS =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else
        ((n.centralBinom / 2 : ℕ) : R) +
          ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : R) * q m := by
    ext n
    rw [coeff_mk]
    split_ifs with hn
    · rw [hn, coeff_zero_eq_constantCoeff_apply, map_add, map_mul, map_mul, map_mul, hcat0,
        hMS0, zero_mul, mul_zero, add_zero]
    · exact exAA_C_transform q n (by omega)
  rw [hT] at hODE
  exact exAA_expNeg_unique _ Y hY0 hODE

/-- **Integrality of `exp(-Σ C_n ξ^n / n)`.** There is a power series over `ℤ[y]` with constant
coefficient `1` whose image over `ℚ[y]` is `exp(-Σ_{n ≥ 1} C_n ξ^n / n)`. -/
theorem exAE_exp_C_integral :
    ∃ Y : PowerSeries (Polynomial ℤ), constantCoeff Y = 1 ∧
      Y.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) =
        exAA_expNeg (fun n : ℕ ↦ (exAE_C n).map (Int.castRingHom ℚ)) := by
  obtain ⟨W, hW0, hW⟩ := exAE_expq_integral
  set ι : Polynomial ℤ →+* Polynomial ℚ := Polynomial.mapRingHom (Int.castRingHom ℚ) with hι
  set catZ : PowerSeries (Polynomial ℤ) := exAA_catR (Polynomial ℤ) with hcatZ
  have hsZ : HasSubst catZ := exAA_catR_hasSubst _
  have hcatZ0 : constantCoeff catZ = 0 := exAA_catR_constantCoeff _
  set JZ : PowerSeries (Polynomial ℤ) := invOfUnit (1 + catZ) 1 with hJZ
  have hJZ1 : (1 + catZ) * JZ = 1 :=
    mul_invOfUnit _ _ (by rw [map_add, map_one, hcatZ0, add_zero, Units.val_one])
  have hcatmap : catZ.map ι = exAA_catR (Polynomial ℚ) := (exAA_catR_map ι).1
  have hJ : (1 + exAA_catR (Polynomial ℚ)) * JZ.map ι = 1 := by
    have h := congrArg (PowerSeries.map ι) hJZ1
    rwa [map_mul, map_add, map_one, hcatmap] at h
  refine ⟨W.subst catZ * JZ, ?_, ?_⟩
  · have hJZ0 : constantCoeff JZ = 1 := by
      have h := congrArg constantCoeff hJZ1
      rwa [map_mul, map_add, map_one, hcatZ0, add_zero, one_mul] at h
    rw [map_mul, hJZ0, mul_one, ← coeff_zero_eq_constantCoeff_apply,
      exAA_coeff_subst catZ W hcatZ0 0 0 le_rfl]
    simp [hW0]
  · have hsub : PowerSeries.map ι (W.subst catZ) = (W.map ι).subst (catZ.map ι) :=
      map_subst hsZ W
    rw [map_mul, hsub, hW, hcatmap, exAE_un_catalan_transform _ _ hJ]
    refine congrArg exAA_expNeg (funext fun n ↦ ?_)
    rw [exAE_C, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_C, eq_intCast,
      Int.cast_natCast, Polynomial.C_eq_natCast]
    refine congrArg _ (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast, Int.cast_natCast,
      Polynomial.C_eq_natCast]

/-- **The integral unit (J108, tex 3948-3953).** There is a power series `U` over `ℤ[y]` with
constant coefficient `1` whose image over `ℚ[y]` is `exp(-Σ_{n ≥ 1} B_n(y) s^n / n)`: this unit
"is integral to all orders". -/
theorem exAE_exp_integral :
    ∃ U : PowerSeries (Polynomial ℤ), constantCoeff U = 1 ∧
      U.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) =
        exAA_expNeg (fun n : ℕ ↦ (exAE_B n).map (Int.castRingHom ℚ)) := by
  obtain ⟨Y, -, hY⟩ := exAE_exp_C_integral
  set BQ : ℕ → Polynomial ℚ := fun n ↦ (exAE_B n).map (Int.castRingHom ℚ) with hBQ
  have hC : exAA_expNeg (fun n : ℕ ↦ (exAE_C n).map (Int.castRingHom ℚ)) =
      rescale (1 - Polynomial.X : Polynomial ℚ) (exAA_expNeg BQ) := by
    rw [← exAE_un_rescale]
    refine exAE_un_expNeg_congr _ _ fun n hn ↦ ?_
    conv_lhs => rw [(exAE_height_divisibility n hn).1]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X]
  have hcoeff : ∀ n : ℕ, (coeff n Y).map (Int.castRingHom ℚ) =
      (1 - Polynomial.X) ^ n * coeff n (exAA_expNeg BQ) := by
    intro n
    have h := congrArg (coeff n) hY
    rwa [coeff_map, hC, coeff_rescale] at h
  choose P hP _ using fun n ↦ exAA_gauss n (coeff n (exAA_expNeg BQ)) (coeff n Y) (hcoeff n)
  have hmap : (PowerSeries.mk P).map (Polynomial.mapRingHom (Int.castRingHom ℚ)) =
      exAA_expNeg BQ := by
    ext n : 1
    rw [coeff_map, coeff_mk]
    exact hP n
  refine ⟨PowerSeries.mk P, ?_, hmap⟩
  have h0 := hP 0
  rw [coeff_zero_eq_constantCoeff_apply, exAA_expNeg_constantCoeff,
    ← Polynomial.map_one (Int.castRingHom ℚ)] at h0
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  exact Polynomial.map_injective _ (RingHom.injective_int _) h0

end

end Ising3D
