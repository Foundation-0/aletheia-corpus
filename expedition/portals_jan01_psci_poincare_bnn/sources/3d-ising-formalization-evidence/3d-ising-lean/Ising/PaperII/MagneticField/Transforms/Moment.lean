import Ising.PaperII.MagneticField.Transforms.SpinSum
import Ising.PaperII.MagneticField.Transforms.Subst
import Ising.PaperII.MagneticField.Transforms.Dtransform

/-!
# Stage ExAI (second part): the finite bridge for `G_L` and moment vanishing

`cubic_ising_onsager.tex`, tex l.807-822.

* `exAI_bridge_series`: equation `field:finite-bridge` for the series `G_L`:
  `G_L(y(v), ξ) (1 + v)^{3N} = P_L(v, 1 - 4ξ)` in `R⟦v⟧⟦ξ⟧`, `y(v) = ((1 - v)/(1 + v))²`;
* `exAI_mv_finite`: the finite-volume form of `field:moment-vanishing`, for every torus of side
  `L ≥ 3`: `N [v^m] ([ξ^n] D_L)(y(v)) = -n (-4)^n Σ_{k ≤ m} binom(k, n) [v^m q^k] log P_L`, i.e.
  `D_L(y(v), ξ) = -(ξ/N) ∂_ξ log P_L(v, 1 - 4ξ)`;
* `exAI_PhiShift n`: the series `[s^n] Φ(v, 1 + s) = Σ_m v^m Σ_{k ≤ m} binom(k, n) φ_{m,k}`;
* `exAI_mv_coeff`, `exAI_mv_series`: equation `field:moment-vanishing`,
  `C_n(y(v)) = D_n(y(v)) = (-1)^{n+1} 4^n n [s^n] Φ(v, 1 + s)` as power series in `v`;
* `exAI_mv_order`: the right side vanishes to thermal order at least `n`;
* `exAI_mv_dvd`: hence `(1 - y)^n ∣ C_n` in `ℤ[y]`, a second proof of the divisibility of
  Theorem ons:height (a) (stage ExAE proves it on free-boundary boxes).
-/

open Polynomial
open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The finite bridge for `G_L` -/

/-- **Equation `field:finite-bridge` (tex l.809-812) for the series `G_L`.** Let `L ≥ 3`,
`N = L³`. In `R⟦v⟧⟦ξ⟧` (power series in `ξ` whose coefficients are power series in `v`), for
every commutative ring `R`: `G_L(y(v), ξ) · (1 + v)^{3N} = P_L(v, 1 - 4ξ)`, where
`y(v) = ((1 - v)/(1 + v))²` is substituted in the coefficients of `G_L` (`exAI_yv R`). -/
theorem exAI_bridge_series (R : Type*) [CommRing R] (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    PowerSeries.map (exAI_yv R) (exAI_G L) *
        PowerSeries.C ((1 + PowerSeries.X : R⟦X⟧) ^ (3 * L ^ 3)) =
      ((MvPolynomial.aeval ![C (PowerSeries.X : R⟦X⟧), 1 - C 4 * X] (exAI_P L) :
        Polynomial R⟦X⟧) : PowerSeries R⟦X⟧) := by
  rw [← exAI_ss_bridge R L hL, exAI_G_eq_W, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.polynomial_map_coe]

/-- The substitution `y ↦ y(v)` in `G_L` over `ℚ[y]` is the substitution in `G_L` over
`ℤ[y]`. -/
theorem exAI_mv_map_Gser (L : ℕ) [NeZero L] :
    PowerSeries.map exAI_yvQ (exAI_Gser L) = PowerSeries.map (exAI_yv ℚ) (exAI_G L) := by
  ext n : 1
  rw [exAI_Gser, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map,
    coe_mapRingHom, exAI_yvQ_map]

/-! ### Moment vanishing at finite volume -/

/-- The regrouping of `P_L(v, 1 - 4ξ)` in `ℚ⟦v⟧⟦ξ⟧` is not zero. -/
theorem exAI_mv_slice_ne_zero (L : ℕ) [NeZero L] :
    exAI_slice ℚ ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_Pxi L) :
      MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) ≠ 0 := by
  intro h
  have h1 := exAI_sl_coeff ℚ ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_Pxi L) :
    MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) 0 0
  rw [h, map_zero, map_zero, MvPolynomial.coeff_coe, MvPolynomial.coeff_map] at h1
  have h2 : (exAI_Pxi L).coeff (Finsupp.single 0 0 + Finsupp.single 1 0) = 1 := by
    rw [← exAI_sb_constantCoeff_Pxi L, MvPolynomial.constantCoeff_eq]
    simp
  rw [h2] at h1
  simp at h1

/-- **The transformed density through the high-temperature polynomial.** For every torus of
side `L ≥ 3`, in `ℚ⟦v⟧⟦ξ⟧`: `N · D_L(y(v), ξ) = -ξ ∂_ξ log P_L(v, 1 - 4ξ)`, `N = L³`; the
logarithm on the right is the regrouping of the formal logarithm in `ℚ⟦v, ξ⟧`. -/
theorem exAI_mv_DL_slice (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    ((L ^ 3 : ℕ) : PowerSeries ℚ⟦X⟧) * PowerSeries.map exAI_yvQ (exAI_DL L) =
      -(PowerSeries.X * d⁄dX (exAI_slice ℚ ((PowerSeries.log ℚ).subst
        ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_Pxi L) : MvPowerSeries (Fin 2) ℚ) -
          1)))) := by
  set Pser := exAI_slice ℚ ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_Pxi L) :
    MvPolynomial (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ) with hPser
  set Us := exAI_slice ℚ ((PowerSeries.log ℚ).subst
    ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_Pxi L) : MvPowerSeries (Fin 2) ℚ) - 1))
    with hUs
  set Gv := PowerSeries.map exAI_yvQ (exAI_Gser L) with hGv
  set Dv := PowerSeries.map exAI_yvQ (exAI_DL L) with hDv
  set u : ℚ⟦X⟧ := (1 + PowerSeries.X) ^ (3 * L ^ 3) with hu
  -- the bridge
  have hbr : Gv * PowerSeries.C u = Pser := by
    rw [hGv, exAI_mv_map_Gser, hu, exAI_bridge_series ℚ L hL, hPser, exAI_sl_Pxi]
  -- the logarithmic derivative of `G_L(y(v), ξ)`
  have hD : ((L ^ 3 : ℕ) : PowerSeries ℚ⟦X⟧) * (Dv * Gv) = -(PowerSeries.X * d⁄dX Gv) := by
    have h := congrArg (PowerSeries.map exAI_yvQ) (exAI_DL_mul L)
    rw [map_mul, map_mul, map_neg, map_mul, map_natCast, PowerSeries.map_X,
      ← exAE_ld_derivative_map] at h
    exact h
  -- the same for `P_L(v, 1 - 4ξ)`
  have hder : d⁄dX (Gv * PowerSeries.C u) = d⁄dX Gv * PowerSeries.C u := by
    ext n : 1
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_derivative]
    ring
  have hlog : Pser * d⁄dX Us = d⁄dX Pser := exAI_sb_logderiv L
  have hne : Pser ≠ 0 := exAI_mv_slice_ne_zero L
  refine mul_right_cancel₀ hne ?_
  rw [← hbr] at hlog ⊢
  linear_combination PowerSeries.C u * hD + PowerSeries.X * hlog + PowerSeries.X * hder

/-- **Moment vanishing at finite volume.** For every torus of side `L ≥ 3` and all `m`, `n`:
`N [v^m] ([ξ^n] D_L)(y(v)) = -n (-4)^n Σ_{k ≤ m} binom(k, n) [v^m q^k] log P_L(v, q)`, with
`N = L³` and `y(v) = ((1 - v)/(1 + v))²`. -/
theorem exAI_mv_finite (L : ℕ) [NeZero L] (hL : 3 ≤ L) (m n : ℕ) :
    (L : ℚ) ^ 3 * PowerSeries.coeff m (exAI_yvQ (PowerSeries.coeff n (exAI_DL L))) =
      -((n : ℚ) * ((-4 : ℚ) ^ n * ∑ k ∈ Finset.range (m + 1), (Nat.choose k n : ℚ) *
        MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) (exAI_logP L))) := by
  have h := congrArg (PowerSeries.coeff m)
    (congrArg (PowerSeries.coeff n) (exAI_mv_DL_slice L hL))
  have hN : ((L ^ 3 : ℕ) : PowerSeries ℚ⟦X⟧) =
      PowerSeries.C (PowerSeries.C ((L : ℚ) ^ 3)) := by
    push_cast
    rw [map_pow, map_pow, map_natCast, map_natCast]
  have hn : ((n : ℕ) : ℚ⟦X⟧) = PowerSeries.C (n : ℚ) := (map_natCast _ n).symm
  rw [hN, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, map_neg,
    map_neg, exAE_ld_coeff_X_mul_derivative, hn, PowerSeries.coeff_C_mul, exAI_sl_coeff,
    exAI_sb_coeff_log_Pxi] at h
  exact h

/-! ### Moment vanishing -/

/-- The coefficient of `s^n` in `Φ(v, 1 + s)`, as a power series in `v`:
`[s^n] Φ(v, 1 + s) = Σ_m v^m Σ_{k ≤ m} binom(k, n) φ_{m,k}`, where
`φ_{m,k} = [v^m q^k] Φ` vanishes for `k > m` (`exAI_coeff_Phi_qdeg`), so that the coefficient of
`v^m` of `Φ` is a polynomial in `q` in which `q = 1 + s` can be substituted. -/
def exAI_PhiShift (n : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun m ↦ ∑ k ∈ Finset.range (m + 1), (Nat.choose k n : ℚ) *
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi

/-- **Equation `field:moment-vanishing` (tex l.819-821), coefficientwise.** For `n ≥ 1` and
every `m`: `[v^m] C_n(y(v)) = (-1)^{n+1} 4^n n Σ_{k ≤ m} binom(k, n) φ_{m,k}`, with
`y(v) = ((1 - v)/(1 + v))²` and `φ_{m,k} = [v^m q^k] Φ`. -/
theorem exAI_mv_coeff (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    PowerSeries.coeff m (exAI_yv ℚ (exAE_C n)) =
      (-1 : ℚ) ^ (n + 1) * 4 ^ n * n * ∑ k ∈ Finset.range (m + 1), (Nat.choose k n : ℚ) *
        MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi := by
  have hL : 3 ≤ 2 * n + m + 3 := by omega
  have h := exAI_mv_finite (2 * n + m + 3) hL m n
  rw [exAI_DL_coeff_stable (2 * n + m + 3) n hn (by omega), exAI_yvQ_map] at h
  have hsum : ∑ k ∈ Finset.range (m + 1), (Nat.choose k n : ℚ) *
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) (exAI_logP (2 * n + m + 3)) =
      ((2 * n + m + 3 : ℕ) : ℚ) ^ 3 * ∑ k ∈ Finset.range (m + 1), (Nat.choose k n : ℚ) *
        MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [exAI_coeff_logP_stable hL (by omega : m < 2 * n + m + 3) k]
    ring
  rw [hsum] at h
  have hN : (((2 * n + m + 3 : ℕ) : ℚ)) ^ 3 ≠ 0 := by positivity
  have h4 : (-4 : ℚ) ^ n = (-1) ^ n * 4 ^ n := by
    rw [← mul_pow]
    norm_num
  rw [h4] at h
  refine mul_left_cancel₀ hN ?_
  rw [h]
  ring

/-- **Equation `field:moment-vanishing` (tex l.819-821):**
`C_n(y(v)) = (-1)^{n+1} 4^n n [s^n] Φ(v, 1 + s)` as power series in `v`, for `n ≥ 1`, where
`y(v) = ((1 - v)/(1 + v))²`. (By `exAI_D_eq_C` the left side is `D_n(y(v))`.) -/
theorem exAI_mv_series (n : ℕ) (hn : 1 ≤ n) :
    exAI_yv ℚ (exAE_C n) =
      PowerSeries.C ((-1 : ℚ) ^ (n + 1) * 4 ^ n * n) * exAI_PhiShift n := by
  ext m
  rw [exAI_mv_coeff n hn m, PowerSeries.coeff_C_mul, exAI_PhiShift, PowerSeries.coeff_mk]

/-- **Thermal order (tex l.822).** The series `[s^n] Φ(v, 1 + s)` vanishes to order at least `n`
in `v`: by the degree bound in `q`, `φ_{m,k} = 0` for `k > m`, and `binom(k, n) = 0` for
`k < n`. -/
theorem exAI_mv_order (n m : ℕ) (hm : m < n) : PowerSeries.coeff m (exAI_PhiShift n) = 0 := by
  rw [exAI_PhiShift, PowerSeries.coeff_mk]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk2 : k < n := lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hm
  rw [Nat.choose_eq_zero_of_lt hk2, Nat.cast_zero, zero_mul]

/-- **Divisibility, second proof (tex l.822).** For `n ≥ 1`, `(1 - y)^n` divides `C_n = D_n` in
`ℤ[y]`: `C_n(y(v))` vanishes to order `n` in `v` and `1 - y(v) = 4v/(1 + v)²` has a simple zero
at `v = 0` (`exAI_dvd_of_yv_order`). Stage ExAE proves the same divisibility on free-boundary
boxes (`exAE_C_dvd`); this proof does not use it. -/
theorem exAI_mv_dvd (n : ℕ) (hn : 1 ≤ n) : (1 - X : ℤ[X]) ^ n ∣ exAE_C n := by
  refine exAI_dvd_of_yv_order n (exAE_C n) fun m hm ↦ ?_
  rw [exAI_mv_series n hn, PowerSeries.coeff_C_mul, exAI_mv_order n m hm, mul_zero]

end

end Ising3D
