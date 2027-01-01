import Ising.PaperII.MagneticField.Transforms.PhiMain
import Ising.PaperII.MagneticField.Transforms.Unit
import Ising.PaperII.MagneticField.Matchings.NewtonDefs

/-!
# Stage ExAI: high-temperature tori in a field — `Φ`, the arrays, the finite bridge, `D_n = C_n`
# (entry points)

`cubic_ising_onsager.tex`, subsections "Thermal and magnetic coefficients" (tex l.765-794) and
"The finite-volume identity" (tex l.807-827), appendices "Integer product factors and
convergence" (tex l.3948-3953) and "Locality and the high-temperature domain" (tex l.4000-4005).
One entry point per inventory entry of the stage.

First part (file `ExAIPhiMain.lean`, imported here):

* J63 `exAI_normalization`; J64 `exAI_stab`, `exAI_stab_sharp`; J116 `exAI_locality_graph`,
  `exAI_locality_torus`; J65 `exAI_arrays_q0`; J66 (a) `exAI_integral`; J117
  `exAI_log_derivative_integral`.

Second part (this file):

* J69, J70 `exAI_bridge`: the Catalan variable, `G_L(y, ξ) = Q_L^mag(y, ζ)/(1 + ζ)^N` is a
  polynomial in `ξ` of degree at most `N/2` with coefficients in `ℤ[y]` and constant term one,
  and equation `field:finite-bridge`, `G_L = P_L(v, 1 - 4ξ)/(1 + v)^{3N}` with
  `y = ((1 - v)/(1 + v))²`, as series in `v` and for real numbers;
* J71, J72, J75 `exAI_Dtransform`: equation `field:D-transform`, the stable coefficients
  `D_n ∈ ℤ[y]` of degree at most `3n`, `D_n = C_n` (the two routes give the same polynomials),
  the finite Yang–Lee form `[ξ^n] D_L = 4^n M_{n,L}/2` and the physical moments;
* J73 `exAI_moment_vanishing`: equation `field:moment-vanishing`, the thermal order, and the
  divisibility `(1 - y)^n ∣ D_n`;
* J74 `exAI_Bpoly`: equation `field:B-polynomial`, `B_n = D_n/(1 - y)^n ∈ ℤ[y]` of degree at
  most `2n` is the polynomial `B_n` of (ons:Bn-def);
* J108 `exAI_finite_unit`: the finite unit `Ĝ_L`, its normalised logarithm, the Bezout form
  and the integrality of `exp(-Σ B_n s^n / n)`;
* `exAI_P_eq_exAL_P`: the torus polynomial of this stage is the one of stage ExAL.
-/

open Polynomial MeasureTheory
open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- **J69, J70 — the Catalan variable and equation `field:finite-bridge` (tex l.807-813).** Let
`L ≥ 3` and `N = L³`.

(1) The formal inverse `ζ(ξ)` of `ξ = ζ/(1 + ζ)²` (the Catalan series `exAA_catR`, with integer
coefficients) satisfies `ζ = ξ (1 + ζ)²` and `(1 - ζ)² = (1 - 4ξ)(1 + ζ)²`, so that
`q = 1 - 4ξ = ((1 - ζ)/(1 + ζ))²`.

(2) `G_L(y, ξ) := Q_L^mag(y, ζ)/(1 + ζ)^N` satisfies `G_L (1 + ζ)^N = Q_L^mag(y, ζ(ξ))` and is
"an integral series in `ξ` with polynomial coefficients in `y`": it is the polynomial
`W_L(y, ξ) ∈ ℤ[y][ξ]` of the reciprocal basis, of degree at most `N/2` in `ξ`, with constant
term one.

(3) The finite bridge: with `y = y(v) = ((1 - v)/(1 + v))²` substituted in the coefficients
(`exAI_yv R`), `G_L(y(v), ξ) · (1 + v)^{3N} = P_L(v, 1 - 4ξ)` in `R⟦v⟧⟦ξ⟧`, for every
commutative ring `R`; and for real numbers `v ≠ -1`, `ξ`:
`G_L(((1 - v)/(1 + v))², ξ) = P_L(v, 1 - 4ξ)/(1 + v)^{3N}`.

The identity behind (3) holds in every commutative ring, without denominators:
`exAI_ss_spin_sum`, `exAI_ss_W` (file `ExAISpinSum.lean`). -/
theorem exAI_bridge (R : Type*) [CommRing R] (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (exAA_catR ℤ[X] = PowerSeries.X * (1 + exAA_catR ℤ[X]) ^ 2 ∧
      (1 - exAA_catR ℤ[X]) ^ 2 = (1 - 4 * PowerSeries.X) * (1 + exAA_catR ℤ[X]) ^ 2) ∧
    (exAI_G L * (1 + exAA_catR ℤ[X]) ^ (L ^ 3) =
        ((exAH_Q L : (ℤ[X])[X]) : (ℤ[X])⟦X⟧).subst (exAA_catR ℤ[X]) ∧
      exAI_G L = ((exAH_W L : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) ∧
      (exAH_W L).natDegree ≤ L ^ 3 / 2 ∧
      PowerSeries.constantCoeff (exAI_G L) = 1) ∧
    PowerSeries.map (exAI_yv R) (exAI_G L) *
        PowerSeries.C ((1 + PowerSeries.X : R⟦X⟧) ^ (3 * L ^ 3)) =
      ((MvPolynomial.aeval ![C (PowerSeries.X : R⟦X⟧), 1 - C 4 * X] (exAI_P L) :
        Polynomial R⟦X⟧) : PowerSeries R⟦X⟧) ∧
    ∀ v ξ : ℝ, 1 + v ≠ 0 →
      ((exAH_W L).map (eval₂RingHom (Int.castRingHom ℝ) (((1 - v) / (1 + v)) ^ 2))).eval ξ =
        MvPolynomial.aeval ![v, 1 - 4 * ξ] (exAI_P L) / (1 + v) ^ (3 * L ^ 3) :=
  ⟨⟨exAA_catR_eq ℤ[X], exAA_catR_sq ℤ[X]⟩,
    ⟨exAI_G_mul L, exAI_G_eq_W L, (exAH_W_spec L).1, exAI_G_constantCoeff L⟩,
    exAI_bridge_series R L hL, fun v ξ hv ↦ exAI_ss_bridge_real L hL v ξ hv⟩

/-- **J71, J72, J75 — equation `field:D-transform`, the stable coefficients, `D_n = C_n`
(tex l.814-818, l.827, l.524).**

(1) For every torus (`N = L³`), the transformed density `D_L = -(ξ/N) ∂_ξ log G_L` satisfies
`N D_L G_L = -ξ ∂_ξ G_L` and
`D_L(y, ξ) = ζ/(1 - ζ) - (1 + ζ)/(1 - ζ) · ρ_L(y, ζ)`, where `ζ = ζ(ξ)` is the Catalan series,
`1/(1 - ζ)` is `exAA_catInvR` and `ρ_L = (ζ/N) ∂_ζ log Q_L^mag` is the down-spin density
(`exAH_rhoL L`).

(2) For `n ≥ 1` the stable coefficient `D_n` is an integer polynomial: its image in `ℚ[y]` is
`[ξ^n] D_L` for EVERY torus of side `L ≥ 2n`, and it has degree at most `3n`.

(3) The two routes give the same polynomials: `D_n = C_n` (`exAE_C n`, (ons:moment-poly)).

(4) The finite Yang–Lee factorisation: for every torus, `K ≥ 0` and `n ≥ 1`,
`[ξ^n] D_L (e^{-4K}) = 4^n M_{n,L}/2`, `M_{n,L} = ∫ λ^n dν_{L,K}`; and the physical moments:
`D_n(e^{-4K}) = 4^n M_n/2` with `M_n = ∫ λ^n dν_K` the moments of the thermodynamic measure, at
every ferromagnetic temperature. -/
theorem exAI_Dtransform :
    (∀ (L : ℕ) [NeZero L],
      ((L ^ 3 : ℕ) : (ℚ[X])⟦X⟧) * (exAI_DL L * exAI_Gser L) =
        -(PowerSeries.X * d⁄dX (exAI_Gser L)) ∧
      exAI_DL L = exAA_catR ℚ[X] * exAA_catInvR ℚ[X] -
        (1 + exAA_catR ℚ[X]) * exAA_catInvR ℚ[X] *
          (exAH_rhoL L).subst (exAA_catR ℚ[X])) ∧
    (∀ n : ℕ, 1 ≤ n →
      (∀ (L : ℕ) [NeZero L], 2 * n ≤ L →
        (exAI_D n).map (Int.castRingHom ℚ) = PowerSeries.coeff n (exAI_DL L)) ∧
      (exAI_D n).natDegree ≤ 3 * n) ∧
    (∀ n : ℕ, 1 ≤ n → exAI_D n = exAE_C n) ∧
    (∀ (L : ℕ) [NeZero L] (K : ℝ), 0 ≤ K → ∀ n : ℕ, 1 ≤ n →
      aeval (exAE_y K) (PowerSeries.coeff n (exAI_DL L)) =
        (4 : ℝ) ^ n * (∫ t, t ^ n ∂(exAH_nuL L K)) / 2) ∧
    (∀ K : ℝ, 0 ≤ K → ∀ n : ℕ, 1 ≤ n →
      aeval (exAE_y K) (exAI_D n) = (4 : ℝ) ^ n * (∫ t, t ^ n ∂(exAH_nu K)) / 2) :=
  ⟨fun L _ ↦ ⟨exAI_DL_mul L, exAI_DL_eq L⟩,
    fun n hn ↦ ⟨fun L _ hL ↦ exAI_D_spec n hn L hL, exAI_D_natDegree_le n hn⟩,
    exAI_D_eq_C, fun L _ K hK n hn ↦ exAI_DL_moment L K hK n hn,
    fun K hK n hn ↦ exAI_D_moment K hK n hn⟩

/-- **J73 — equation `field:moment-vanishing` (tex l.819-822).** Let `n ≥ 1` and
`y(v) = ((1 - v)/(1 + v))²`.

(1) `D_n(y(v)) = (-1)^{n+1} 4^n n [s^n] Φ(v, 1 + s)` as power series in `v` (and the same for
`C_n = D_n`), where `[s^n] Φ(v, 1 + s) = Σ_m v^m Σ_{k ≤ m} binom(k, n) φ_{m,k}`
(`exAI_PhiShift n`), `φ_{m,k} = [v^m q^k] Φ`.

(2) The right side vanishes to thermal order at least `n`.

(3) Hence `(1 - y)^n` divides `D_n` (and `C_n`) in `ℤ[y]`: `1 - y(v) = 4v/(1 + v)²` has a
simple zero at `v = 0` (`exAI_dvd_of_yv_order`; this is a second proof of the divisibility of
Theorem ons:height (a), independent of the free-boundary boxes of stage ExAE).

The finite-volume form of (1) for every torus of side `L ≥ 3` is `exAI_mv_finite`. -/
theorem exAI_moment_vanishing (n : ℕ) (hn : 1 ≤ n) :
    exAI_yv ℚ (exAI_D n) =
      PowerSeries.C ((-1 : ℚ) ^ (n + 1) * 4 ^ n * n) * exAI_PhiShift n ∧
    exAI_yv ℚ (exAE_C n) =
      PowerSeries.C ((-1 : ℚ) ^ (n + 1) * 4 ^ n * n) * exAI_PhiShift n ∧
    (∀ m : ℕ, PowerSeries.coeff m (exAI_PhiShift n) =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose k n : ℚ) *
        MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi) ∧
    (∀ m : ℕ, m < n → PowerSeries.coeff m (exAI_PhiShift n) = 0) ∧
    (1 - X : ℤ[X]) ^ n ∣ exAI_D n ∧ (1 - X : ℤ[X]) ^ n ∣ exAE_C n := by
  refine ⟨?_, exAI_mv_series n hn, fun m ↦ ?_, fun m hm ↦ exAI_mv_order n m hm, ?_,
    exAI_mv_dvd n hn⟩
  · rw [exAI_D_eq_C n hn]
    exact exAI_mv_series n hn
  · rw [exAI_PhiShift, PowerSeries.coeff_mk]
  · rw [exAI_D_eq_C n hn]
    exact exAI_mv_dvd n hn

/-- **J74 — equation `field:B-polynomial` (tex l.823-825).** For `n ≥ 1`,
`B_n = D_n/(1 - y)^n ∈ ℤ[y]` has degree at most `2n`, and it is the polynomial `B_n` of
(ons:Bn-def) (`exAE_B n`): `D_n = (1 - y)^n B_n`, the quotient of `D_n` by the monic polynomial
`(y - 1)^n` is `(-1)^n B_n`, and `B_n` is the only polynomial with `D_n = (1 - y)^n B_n`. -/
theorem exAI_Bpoly (n : ℕ) (hn : 1 ≤ n) :
    exAI_D n = (1 - X) ^ n * exAE_B n ∧ (exAE_B n).natDegree ≤ 2 * n ∧
    (-1) ^ n * (exAI_D n /ₘ (X - 1) ^ n) = exAE_B n ∧
    ∀ P : ℤ[X], exAI_D n = (1 - X) ^ n * P → P = exAE_B n := by
  have h := exAE_height_divisibility n hn
  refine ⟨?_, h.2, ?_, fun P hP ↦ exAE_B_unique n hn P ?_⟩
  · rw [exAI_D_eq_C n hn]
    exact h.1
  · rw [exAI_D_eq_C n hn]
    rfl
  · rw [← exAI_D_eq_C n hn]
    exact hP

/-- **J108 — the finite integral unit and its Bezout form (tex l.3948-3953).** Let `L ≥ 3` and
`N = L³`.

(1) For every `n`, `[ξ^n] G_L ∈ ℤ[y]` is divisible by `(1 - y)^n`.

(2) With `s = (1 - y) ξ` this gives the unit `Ĝ_L(y, s) ∈ 1 + s ℤ[y][[s]]`:
`G_L(y, ξ) = Ĝ_L(y, (1 - y) ξ)`.

(3) Its normalised logarithm: for `1 ≤ n ≤ L/2`, `N^{-1} [s^n] log Ĝ_L = -B_n(y)/n`; and for
`2R ≤ L`, `Ĝ_L ≡ exp(-Σ_n B_n s^n / n)^N` modulo `s^{R+1}`.

(4) There are integers `u₁`, `u₂` with `u₁ L³ + u₂ (L + 1)³ = 1`, and for all such integers and
`2R ≤ L`: `exp(-Σ_n B_n s^n / n) ≡ Ĝ_L^{u₁} Ĝ_{L+1}^{u₂}` modulo `s^{R+1}`, the right side being
a power series over `ℤ[y]` (negative powers are powers of the inverse series).

(5) The unit `exp(-Σ_{n ≥ 1} B_n(y) s^n / n)` is integral to all orders.

The successive extraction of the factors `1 - A_n s^n` from this unit and the degree bound are
`exAE_main_J108` (stage ExAE). -/
theorem exAI_finite_unit (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (∀ n : ℕ, (1 - X : ℤ[X]) ^ n ∣ PowerSeries.coeff n (exAI_G L)) ∧
    (PowerSeries.constantCoeff (exAI_Ghat L) = 1 ∧
      exAI_G L = PowerSeries.rescale (1 - X : ℤ[X]) (exAI_Ghat L)) ∧
    (∀ n : ℕ, 1 ≤ n → 2 * n ≤ L →
      ((L : ℚ) ^ 3)⁻¹ • PowerSeries.coeff n ((PowerSeries.log ℚ[X]).subst
          ((exAI_Ghat L).map (mapRingHom (Int.castRingHom ℚ)) - 1) : (ℚ[X])⟦X⟧) =
        -((n : ℚ)⁻¹ • (exAE_B n).map (Int.castRingHom ℚ))) ∧
    (∀ r : ℕ, 2 * r ≤ L → ∀ k ≤ r,
      PowerSeries.coeff k ((exAI_Ghat L).map (mapRingHom (Int.castRingHom ℚ))) =
        PowerSeries.coeff k
          (exAA_expNeg (fun n : ℕ ↦ (exAE_B n).map (Int.castRingHom ℚ)) ^ (L ^ 3))) ∧
    (∃ u₁ u₂ : ℤ, u₁ * (L ^ 3 : ℕ) + u₂ * ((L + 1) ^ 3 : ℕ) = 1) ∧
    (∀ u₁ u₂ : ℤ, u₁ * (L ^ 3 : ℕ) + u₂ * ((L + 1) ^ 3 : ℕ) = 1 →
      ∀ r : ℕ, 2 * r ≤ L → ∀ k ≤ r,
        PowerSeries.coeff k ((exAI_ug_zpow (exAI_Ghat L) u₁ *
            exAI_ug_zpow (exAI_Ghat (L + 1)) u₂).map (mapRingHom (Int.castRingHom ℚ))) =
          PowerSeries.coeff k
            (exAA_expNeg fun n : ℕ ↦ (exAE_B n).map (Int.castRingHom ℚ))) ∧
    ∃ U : (ℤ[X])⟦X⟧, PowerSeries.constantCoeff U = 1 ∧
      U.map (mapRingHom (Int.castRingHom ℚ)) =
        exAA_expNeg (fun n : ℕ ↦ (exAE_B n).map (Int.castRingHom ℚ)) :=
  ⟨exAI_G_coeff_dvd L hL, ⟨exAI_Ghat_constantCoeff L, exAI_G_eq_rescale L hL⟩,
    fun n hn hnL ↦ exAI_Ghat_coeff_log L hL n hn hnL,
    fun r hr ↦ exAI_Ghat_coeff_pow L hL r hr, exAI_bezout_exists L,
    fun u₁ u₂ hu r hr ↦ exAI_bezout L hL r hr u₁ u₂ hu, exAI_unit_integral⟩

/-- **Bridge to stage ExAL.** The torus polynomial `P_L(v, q)` of this stage is the polynomial
`exAL_P L` of stage ExAL (the same formula, written with `exAL_odd`). -/
theorem exAI_P_eq_exAL_P (L : ℕ) [NeZero L] : exAI_P L = exAL_P L := rfl

end

end Ising3D
