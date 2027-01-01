import Ising.PaperII.Arithmetic.FoldedAlgebra.Series
import Ising.PaperII.MagneticField.Transforms.Main
import Ising.Shared.HighField.LatticeGas.MayerValuesMain

/-!
# Stage P2C: the stable coefficients and the formal series `𝓕`, `𝓑`, `f` (Theorem `thm:moment`)

Paper II, `sections/04-coefficient-reconstruction.tex`, lines 314-397, and
`sections/06-magnetic-field.tex`, lines 170-176 and 201-204.

* `p2C_BV_stable`: `B_{V,n} = B_n` for `n ≥ 1` and `2n ≤ L` (the stable value is the library's
  `exAE_B n`); `p2C_canonical` (eq:canonicalF): the coefficients of `𝓕_V` and `𝓑_V` of order
  `n` are those of `𝓕` and `𝓑` as soon as `2n ≤ L`.
* `p2C_ftransform` (audit S4.34, eq:ftransform): `f(t, y) = log(1 + t) - 𝓕((1 - y) t/(1 + t)², y)`
  as an identity of formal power series in `t` over `ℚ[y]`.
* `p2C_FB_primitive` (audit S4.39, eq:FBprimitive): `𝓑 = ξ ∂_ξ 𝓕`, `𝓕 = ∫_0^ξ 𝓑(s)/s ds`,
  `𝓕(0, y) = 0`.
* `p2C_inverse_log` (audit S6.20):
  `-Σ_m G_m tᵐ/m = log(1 + t) - Σ_j (C_j/j) tʲ/(1 + t)^{2j}`.
* `p2C_example_one` (audit S4.38): `G_1 = -y³`, `(1 - y) B_1 = 1 + G_1 = 1 - y³`,
  `B_1 = 1 + y + y²`; `p2C_example_f` (audit S6.25): `[t] f = y³`, hence `B_1 = 1 + y + y²`.
-/

open Polynomial
open scoped TensorProduct PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### Auxiliary facts on the coefficient maps and on substitution -/

/-- The map `ℤ[y] → ℚ(y)` is the map `ℚ[y] → ℚ(y)` after the base change `ℤ[y] → ℚ[y]`. -/
theorem p2C_iota_eq (p : ℤ[X]) : p2C_iota p = p2C_iotaQ (p.map (Int.castRingHom ℚ)) := rfl

/-- The map `ℚ[y] → ℚ(y)` sends `y` to `y`. -/
theorem p2C_iotaQ_X : p2C_iotaQ X = RatFunc.X := RatFunc.algebraMap_X

/-- The map `ℚ[y] → ℚ(y)` is injective. -/
theorem p2C_iotaQ_injective : Function.Injective p2C_iotaQ :=
  IsFractionRing.injective ℚ[X] (RatFunc ℚ)

/-- The map `ℚ[y] → ℚ(y)` on a rational multiple. -/
theorem p2C_iotaQ_smul (c : ℚ) (p : ℚ[X]) : p2C_iotaQ (c • p) = (c : RatFunc ℚ) * p2C_iotaQ p := by
  rw [Polynomial.smul_eq_C_mul, map_mul]
  congr 1
  rw [p2C_iotaQ, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, eq_ratCast]

/-- The series `s = t/(1 + t)²` satisfies `s (1 + t)² = t`. -/
theorem p2C_sSer_rel (R : Type*) [CommRing R] :
    p2C_sSer R * (1 + PowerSeries.X) ^ 2 = PowerSeries.X := by
  have h : ((1 + PowerSeries.X) ^ 2 : R⟦X⟧) *
      PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ 2) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp)
  rw [p2C_sSer]
  linear_combination (PowerSeries.X : R⟦X⟧) * h

/-- The series `s = t/(1 + t)²` has no constant term. -/
theorem p2C_sSer_constantCoeff (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (p2C_sSer R) = 0 := by
  rw [p2C_sSer, map_mul, PowerSeries.constantCoeff_X, zero_mul]

/-- The series `s = t/(1 + t)²` is compatible with every change of the coefficient ring. -/
theorem p2C_sSer_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (p2C_sSer R) = p2C_sSer S := by
  have hu : IsUnit ((1 + PowerSeries.X) ^ 2 : S⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by simp)
  refine hu.mul_left_injective ?_
  have h := congrArg (PowerSeries.map f) (p2C_sSer_rel R)
  rw [map_mul, map_pow, map_add, map_one, PowerSeries.map_X] at h
  exact h.trans (p2C_sSer_rel S).symm

/-- The series `ξ = (1 - y) t/(1 + t)²` over `ℚ[y]` becomes the one over `ℚ(y)`. -/
theorem p2C_xiQ_map : PowerSeries.map p2C_iotaQ p2C_xiQ = p2C_xiE := by
  rw [p2C_xiQ, p2C_xiE, map_mul, p2C_sSer_map, PowerSeries.map_C, map_sub, map_one,
    p2C_iotaQ_X]

/-- The series `ξ = (1 - y) t/(1 + t)²` over `ℚ[y]` has no constant term. -/
theorem p2C_xiQ_constantCoeff : PowerSeries.constantCoeff p2C_xiQ = 0 := by
  rw [p2C_xiQ, map_mul, p2C_sSer_constantCoeff, mul_zero]

/-- The coefficient of `tᵐ` of `F(a(t))`, for `a` without constant term, depends only on the
coefficients of `F` of order at most `m`. -/
theorem p2C_coeff_subst_congr {R : Type*} [CommRing R] {f g a : R⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (m : ℕ)
    (h : ∀ d ≤ m, PowerSeries.coeff d f = PowerSeries.coeff d g) :
    PowerSeries.coeff m (f.subst a : R⟦X⟧) = PowerSeries.coeff m (g.subst a : R⟦X⟧) := by
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha
  rw [PowerSeries.coeff_subst' hs, PowerSeries.coeff_subst' hs]
  refine finsum_congr fun d ↦ ?_
  by_cases hd : d ≤ m
  · rw [h d hd]
  · have h0 : PowerSeries.coeff m (a ^ d) = 0 := by
      obtain ⟨c, rfl⟩ := PowerSeries.X_dvd_iff.2 ha
      rw [mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_right hd]
    rw [h0, smul_zero, smul_zero]

/-- `F(a s) = F_a(s)` with `F_a(ξ) = F(a ξ)`, for a constant `a` and a series `s` without
constant term. -/
theorem p2C_subst_C_mul {R : Type*} [CommRing R] (a : R) (f s : R⟦X⟧)
    (hs : PowerSeries.constantCoeff s = 0) :
    (f.subst (PowerSeries.C a * s) : R⟦X⟧) = ((PowerSeries.rescale a f).subst s : R⟦X⟧) := by
  have h1 : PowerSeries.HasSubst s := PowerSeries.HasSubst.of_constantCoeff_zero' hs
  have h2 : PowerSeries.HasSubst (PowerSeries.C a * s) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_mul, hs, mul_zero])
  ext m
  rw [PowerSeries.coeff_subst' h2, PowerSeries.coeff_subst' h1]
  refine finsum_congr fun d ↦ ?_
  rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, smul_eq_mul,
    smul_eq_mul]
  ring

/-- The coefficients of `log Q_V(t, y)`: `m [tᵐ] log Q_V = H_m[Q_V]` for `m ≥ 1`. -/
theorem p2C_coeff_logOf_QE (L : ℕ) [NeZero L] (m : ℕ) (hm : 1 ≤ m) :
    (m : RatFunc ℚ) * PowerSeries.coeff m
      (PowerSeries.logOf ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧)) = p2C_H L m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hQ1 : PowerSeries.constantCoeff ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) = 1 := by
    rw [Polynomial.constantCoeff_coe, p2C_QE_coeff_zero]
  have hc : PowerSeries.constantCoeff ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) ≠ 0 := by
    rw [hQ1]
    exact one_ne_zero
  have hd := p2C_logOf_deriv hQ1
  have hinv := PowerSeries.mul_inv_cancel _ hc
  have e : PowerSeries.X * d⁄dX ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) *
      ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧)⁻¹ = PowerSeries.X *
      d⁄dX (PowerSeries.logOf ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧)) := by
    rw [← hd]
    linear_combination (PowerSeries.X *
      d⁄dX (PowerSeries.logOf ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧))) * hinv
  rw [p2C_H, e, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
  push_cast
  ring

/-! ### The stable range -/

/-- **Theorem `thm:moment`, stabilisation.** For `n ≥ 1` and every torus of side `L` with
`2n ≤ L` (in particular for `L > 2n`), `B_{V,n}(y) = B_n(y)`, the integer polynomial `exAE_B n`
of the library, which satisfies `(1 - y)ⁿ B_n = ½ binom(2n, n) + Σ_{m=1}^n binom(2n, n+m) G_m`
(eq:moment: `exAE_C`, `exAE_height_divisibility`). -/
theorem p2C_BV_stable (L : ℕ) [NeZero L] (n : ℕ) (hn : 1 ≤ n) (hL : 2 * n ≤ L) :
    p2C_BV L n = p2C_iota (exAE_B n) := by
  have h := (p2C_trace_to_torus L n).2
  have hy : (1 - RatFunc.X : RatFunc ℚ) ^ n ≠ 0 := pow_ne_zero n p2C_one_sub_y_ne_zero
  refine mul_left_cancel₀ hy ?_
  have hC : p2C_iota (exAE_C n) = (1 - RatFunc.X : RatFunc ℚ) ^ n * p2C_iota (exAE_B n) := by
    rw [(exAE_height_divisibility n hn).1, map_mul, map_pow, map_sub, map_one, p2C_iota_eq X,
      Polynomial.map_X, p2C_iotaQ_X]
  rw [h, ← hC, exAE_C, map_add, map_sum]
  congr 1
  · obtain ⟨k, hk⟩ := Nat.two_dvd_centralBinom_of_one_le hn
    have h2 : Nat.centralBinom n / 2 = k := by omega
    have hk' : (Polynomial.C ((k : ℕ) : ℤ) : ℤ[X]) = ((k : ℕ) : ℤ[X]) := by simp
    rw [h2, hk, hk', map_natCast]
    push_cast
    ring
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hm
    rw [exAH_torus_stab m L hm1 (by omega), map_mul, ← p2C_iota_eq]
    congr 1
    simp

/-- **(eq:canonicalF), coefficientwise limits.** For `2n ≤ L` the coefficients of `ξⁿ` of
`𝓕_V` and `𝓑_V` are those of `𝓕` and `𝓑`: the first `N` coefficients are independent of `L` for
`L ≥ 2N`. -/
theorem p2C_canonical (L : ℕ) [NeZero L] (n : ℕ) (hL : 2 * n ≤ L) :
    PowerSeries.coeff n (p2C_FV L) = p2C_iotaQ (PowerSeries.coeff n p2C_Fser) ∧
      PowerSeries.coeff n (p2C_BVser L) = p2C_iotaQ (PowerSeries.coeff n p2C_Bser) := by
  obtain ⟨hF, hB, -⟩ := p2C_foldseries L
  rw [hF, hB, PowerSeries.coeff_mk, PowerSeries.coeff_mk, p2C_Fser, p2C_Bser,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · simp [hn]
  · rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hn, ite_eq_right hn,
      p2C_BV_stable L n (by omega) hL, p2C_iotaQ_smul, ← p2C_iota_eq]
    refine ⟨?_, rfl⟩
    push_cast
    rfl

/-! ### Audit S4.34: the transformation of `f` (eq:ftransform) -/

/-- **Audit S4.34, Theorem `thm:moment`, (eq:ftransform).** As formal power series in `t` with
coefficients in `ℚ[y]`: `f(t, y) = log(1 + t) - 𝓕((1 - y) t/(1 + t)², y)`, where
`f = -Σ_{m ≥ 1} G_m tᵐ/m` and `𝓕 = Σ_{n ≥ 1} B_n ξⁿ/n`. -/
theorem p2C_ftransform :
    p2C_fser = PowerSeries.log ℚ[X] - (p2C_Fser.subst p2C_xiQ : ℚ[X]⟦X⟧) := by
  refine PowerSeries.ext fun m ↦ ?_
  apply p2C_iotaQ_injective
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  have hsQ : PowerSeries.HasSubst p2C_xiQ :=
    PowerSeries.HasSubst.of_constantCoeff_zero' p2C_xiQ_constantCoeff
  have hV := p2C_V_ne_zero (2 * m + 1)
  -- the right side, through the finite torus of side `2m + 1`
  have hR : p2C_iotaQ (PowerSeries.coeff m
      (PowerSeries.log ℚ[X] - (p2C_Fser.subst p2C_xiQ : ℚ[X]⟦X⟧))) =
      PowerSeries.coeff m ((((2 * m + 1 : ℕ) : RatFunc ℚ) ^ 3)⁻¹ • PowerSeries.logOf
        ((p2C_QE (2 * m + 1) : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧)) := by
    have hms : PowerSeries.map p2C_iotaQ (p2C_Fser.subst p2C_xiQ : ℚ[X]⟦X⟧) =
        ((PowerSeries.map p2C_iotaQ p2C_Fser).subst (PowerSeries.map p2C_iotaQ p2C_xiQ) :
          (RatFunc ℚ)⟦X⟧) := PowerSeries.map_subst hsQ p2C_Fser
    rw [p2C_fold_log, ← PowerSeries.coeff_map, map_sub, PowerSeries.map_log, hms, p2C_xiQ_map,
      map_sub, map_sub]
    congr 1
    refine p2C_coeff_subst_congr p2C_xiE_constantCoeff m fun d hd ↦ ?_
    rw [PowerSeries.coeff_map, (p2C_canonical (2 * m + 1) d (by omega)).1]
  rw [hR, PowerSeries.coeff_smul, smul_eq_mul, p2C_fser, PowerSeries.coeff_mk]
  by_cases hm : m = 0
  · subst hm
    rw [ite_eq_left rfl, map_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_logOf, mul_zero]
    rw [Polynomial.constantCoeff_coe, p2C_QE_coeff_zero]
  · have hm1 : 1 ≤ m := by omega
    have hmE : (m : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
    have hlog := p2C_coeff_logOf_QE (2 * m + 1) m hm1
    rw [p2C_H_eq_qL, exAH_torus_stab m (2 * m + 1) hm1 (by omega)] at hlog
    rw [ite_eq_right hm, map_neg, p2C_iotaQ_smul]
    have hc : (((m : ℚ)⁻¹ : ℚ) : RatFunc ℚ) = (m : RatFunc ℚ)⁻¹ := by push_cast; rfl
    rw [hc]
    refine mul_left_cancel₀ hmE ?_
    have hL0 := p2C_L_ne_zero (2 * m + 1)
    rw [mul_left_comm, hlog]
    field_simp

/-! ### Audit S4.39: the primitive (eq:FBprimitive) -/

/-- **Audit S4.39, (eq:FBprimitive).** As formal power series about `ξ = 0`:
`𝓑 = ξ ∂_ξ 𝓕`, `𝓕(ξ, y) = ∫_0^ξ 𝓑(s, y)/s ds` (that is, `[ξⁿ] 𝓕 = [ξⁿ] 𝓑 / n`, the integrand
being regular because `𝓑(0, y) = 0`) and `𝓕(0, y) = 0`. -/
theorem p2C_FB_primitive :
    p2C_Bser = PowerSeries.X * d⁄dX p2C_Fser ∧
      (∀ n : ℕ, PowerSeries.coeff n p2C_Fser = (n : ℚ)⁻¹ • PowerSeries.coeff n p2C_Bser) ∧
      PowerSeries.constantCoeff p2C_Fser = 0 ∧ PowerSeries.constantCoeff p2C_Bser = 0 := by
  have hF0 : PowerSeries.constantCoeff p2C_Fser = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, p2C_Fser, PowerSeries.coeff_mk,
      ite_eq_left rfl]
  have hB0 : PowerSeries.constantCoeff p2C_Bser = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, p2C_Bser, PowerSeries.coeff_mk,
      ite_eq_left rfl]
  refine ⟨?_, fun n ↦ ?_, hF0, hB0⟩
  · ext n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hB0]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, p2C_Bser, p2C_Fser,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero n),
        ite_eq_right (Nat.succ_ne_zero n)]
      have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
      have hc : ((n : ℚ[X]) + 1) = C ((n + 1 : ℕ) : ℚ) := by simp
      rw [hc, mul_comm, ← Polynomial.smul_eq_C_mul, smul_smul, mul_inv_cancel₀ hn, one_smul]
  · rw [p2C_Fser, p2C_Bser, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs with h
    · rw [smul_zero]
    · rfl

/-! ### Audit S6.20: the inverse transformation in logarithmic form -/

/-- The series `𝓕` at `ξ = (1 - y) s` is `Σ_{j ≥ 1} C_j sʲ/j` with `C_j = (1 - y)ʲ B_j`. -/
theorem p2C_Fser_rescale :
    PowerSeries.rescale (1 - X : ℚ[X]) p2C_Fser = p2C_Cser := by
  ext n
  rw [PowerSeries.coeff_rescale, p2C_Fser, p2C_Cser, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · rw [ite_eq_left hn, ite_eq_left hn, mul_zero]
  · rw [ite_eq_right hn, ite_eq_right hn, (exAE_height_divisibility n (by omega)).1,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, mul_smul_comm]

/-- **Audit S6.20.** With `C_j(y) = (1 - y)ʲ B_j(y)`, as formal power series in `t` over `ℚ[y]`:
`-Σ_{m ≥ 1} G_m(y) tᵐ/m = log(1 + t) - Σ_{j ≥ 1} (C_j(y)/j) tʲ/(1 + t)^{2j}`; the sum on the
right is the series `Σ_j C_j sʲ/j` at `s = t/(1 + t)²`. -/
theorem p2C_inverse_log :
    p2C_fser = PowerSeries.log ℚ[X] - (p2C_Cser.subst (p2C_sSer ℚ[X]) : ℚ[X]⟦X⟧) := by
  rw [p2C_ftransform, p2C_xiQ, p2C_subst_C_mul _ _ _ (p2C_sSer_constantCoeff ℚ[X]),
    p2C_Fser_rescale]

/-! ### Audit S4.38 and S6.25: the first coefficient -/

/-- **Audit S4.38.** A single minus spin gives `G_1(y) = -y³`; at `n = 1`, (eq:moment) reduces to
`(1 - y) B_1(y) = 1 + G_1(y) = 1 - y³`, and `B_1(y) = 1 + y + y²`. -/
theorem p2C_example_one :
    exAE_q 1 = -X ^ 3 ∧ exAE_C 1 = 1 + exAE_q 1 ∧ (1 - X) * exAE_B 1 = 1 - X ^ 3 ∧
      exAE_B 1 = 1 + X + X ^ 2 := by
  have hq : exAE_q 1 = -X ^ 3 := by
    apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
    have hS : (Set.range fun K : ℝ ↦ Real.exp (-4 * K)).Infinite := by
      refine Set.infinite_range_of_injective fun a b h ↦ ?_
      have h1 : -4 * a = -4 * b := Real.exp_injective h
      linarith
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hS.mono ?_)
    rintro _ ⟨K, rfl⟩
    have h1 := exAH_q_eval 1 K
    rw [mayerCoeff_one, exAE_y, Polynomial.aeval_def, algebraMap_int_eq,
      ← Polynomial.eval_map] at h1
    change Polynomial.eval (Real.exp (-4 * K)) _ = Polynomial.eval (Real.exp (-4 * K)) _
    rw [h1, Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_neg,
      Polynomial.eval_pow, Polynomial.eval_X, ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  have hC : exAE_C 1 = 1 + exAE_q 1 := by
    simp [exAE_C, Nat.centralBinom]
  have hdiv := (exAE_height_divisibility 1 le_rfl).1
  rw [pow_one] at hdiv
  refine ⟨hq, hC, ?_, ?_⟩
  · rw [← hdiv, hC, hq]
    ring
  · refine (exAE_B_unique 1 le_rfl (1 + X + X ^ 2) ?_).symm
    rw [hC, hq]
    ring

/-- **Audit S6.25.** `[t] f = y³`, hence `B_1(y) = (1 - y³)/(1 - y) = 1 + y + y²`:
`(1 - y) B_1 = 1 - [t] f`. -/
theorem p2C_example_f :
    PowerSeries.coeff 1 p2C_fser = X ^ 3 ∧
      (1 - X : ℚ[X]) * (exAE_B 1).map (Int.castRingHom ℚ) = 1 - PowerSeries.coeff 1 p2C_fser ∧
      (exAE_B 1).map (Int.castRingHom ℚ) = 1 + X + X ^ 2 := by
  obtain ⟨hq, -, h3, hB⟩ := p2C_example_one
  have h1 : PowerSeries.coeff 1 p2C_fser = X ^ 3 := by
    rw [p2C_fser, PowerSeries.coeff_mk, ite_eq_right one_ne_zero, hq]
    simp
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, hB]
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.map_pow]
    ring
  · rw [hB]
    simp

end

end Ising3D
