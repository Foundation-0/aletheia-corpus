import Ising.PaperII.Arithmetic.FoldedAlgebra.Moment
import Ising.PaperII.Pressure.Uniqueness.Moment

/-!
# Stage P2S, part 6b: Theorem `thm:moment` as one statement

Paper II, `sections/04-coefficient-reconstruction.tex`, lines 315-339; problem 5 of the audit of
the main text. Stages C and D prove the clauses separately; here they are assembled into
`p2S_moment`.

Dictionary: `E = ℚ(y) = RatFunc ℚ`, `y = RatFunc.X`, `V = L³`; `B_{V,n} = p2C_BV L n ∈ ℚ(y)`;
`p2C_iota : ℤ[y] → ℚ(y)` and `p2C_iotaQ : ℚ[y] → ℚ(y)` are the inclusions; `B_n = exAE_B n` and
`G_m = exAE_q m`, both in `ℤ[y]`; `𝓑(ξ, y) = p2C_Bser`, `𝓕(ξ, y) = p2C_Fser` and
`f(t, y) = p2C_fser` are power series over `ℚ[y]`; `𝓕_V = p2C_FV L`, `𝓑_V = p2C_BVser L` are the
series (eq:foldseries) over `ℚ(y)`; `p2C_xiQ` is the series `(1 - y) t/(1 + t)²` in `t`.
-/

open Polynomial

open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- **The defining property of `f(t, y)`** (`03`, (eq:newton)), coefficientwise: for `2m ≤ L` the
coefficient of `t^m` in `V⁻¹ log Q_V(t, y)` is that of `f(t, y)`. -/
theorem p2S_f_stable (L : ℕ) [NeZero L] (m : ℕ) (hL : 2 * m ≤ L) :
    ((L : RatFunc ℚ) ^ 3)⁻¹ * PowerSeries.coeff m
        (PowerSeries.logOf ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧)) =
      p2C_iotaQ (PowerSeries.coeff m p2C_fser) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : PowerSeries.constantCoeff
        (PowerSeries.logOf ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧)) = 0 := by
      rw [PowerSeries.constantCoeff_logOf
        (by rw [Polynomial.constantCoeff_coe, p2C_QE_coeff_zero])]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, mul_zero, p2C_fser,
      PowerSeries.coeff_mk]
    simp
  · have hm0 : (m : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hL0 := p2C_L_ne_zero L
    have h1 := p2C_coeff_logOf_QE L m hm
    rw [p2C_H_eq_qL, exAH_torus_stab m L hm hL] at h1
    have h2 : PowerSeries.coeff m p2C_fser =
        -((m : ℚ)⁻¹ • (exAE_q m).map (Int.castRingHom ℚ)) := by
      rw [p2C_fser, PowerSeries.coeff_mk]
      simp only [hm.ne', ↓reduceIte]
    rw [h2, map_neg, p2C_iotaQ_smul]
    push_cast
    linear_combination (norm := (field_simp; ring))
      ((L : RatFunc ℚ) ^ 3)⁻¹ * (m : RatFunc ℚ)⁻¹ * h1

/-- **Theorem `thm:moment` (moment transform), as a whole** (`04`, lines 315-339).

1. For every `n ≥ 1` the value of `B_{V,n}` is independent of `L` once `L > 2n`; its stable value is
   `B_n(y) ∈ ℚ(y)` (already for `L ≥ 2n`).
2. (eq:moment) `(1 - y)ⁿ B_n(y) = ½ binom(2n, n) + Σ_{m=1}^n binom(2n, n+m) G_m(y)`, and this
   equation determines `B_n(y)`.
3. (eq:Bndef) `𝓑 = Σ_{n ≥ 1} B_n(y) ξⁿ`, `𝓕 = Σ_{n ≥ 1} B_n(y) ξⁿ/n`.
4. (eq:canonicalF) Along periodic cubes `𝓕_V → 𝓕` and `𝓑_V → 𝓑` coefficientwise in `ξ`: the
   coefficient of `ξⁿ` has its limiting value as soon as `L ≥ 2n`.
5. (eq:ftransform) For the series `f(t, y)` of (eq:newton), the coefficientwise limit of
   `V⁻¹ log Q_V(t, y)`, `f(t, y) = log(1 + t) - 𝓕((1 - y) t/(1 + t)², y)`. -/
theorem p2S_moment :
    (∀ n : ℕ, 1 ≤ n → ∀ (L : ℕ) [NeZero L], 2 * n ≤ L → p2C_BV L n = p2C_iota (exAE_B n)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (1 - RatFunc.X : RatFunc ℚ) ^ n * p2C_iota (exAE_B n) =
          (Nat.choose (2 * n) n : RatFunc ℚ) / 2 +
            ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : RatFunc ℚ) * p2C_iota (exAE_q m) ∧
        ∀ b : RatFunc ℚ, (1 - RatFunc.X : RatFunc ℚ) ^ n * b =
          (Nat.choose (2 * n) n : RatFunc ℚ) / 2 +
            ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : RatFunc ℚ) * p2C_iota (exAE_q m) →
          b = p2C_iota (exAE_B n)) ∧
    (p2C_Bser = PowerSeries.mk (fun n ↦ if n = 0 then 0 else (exAE_B n).map (Int.castRingHom ℚ)) ∧
      p2C_Fser = PowerSeries.mk
        (fun n ↦ if n = 0 then 0 else (n : ℚ)⁻¹ • (exAE_B n).map (Int.castRingHom ℚ))) ∧
    (∀ (n L : ℕ) [NeZero L], 2 * n ≤ L →
      PowerSeries.coeff n (p2C_FV L) = p2C_iotaQ (PowerSeries.coeff n p2C_Fser) ∧
        PowerSeries.coeff n (p2C_BVser L) = p2C_iotaQ (PowerSeries.coeff n p2C_Bser)) ∧
    (∀ (m L : ℕ) [NeZero L], 2 * m ≤ L →
      ((L : RatFunc ℚ) ^ 3)⁻¹ * PowerSeries.coeff m
          (PowerSeries.logOf ((p2C_QE L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧)) =
        p2C_iotaQ (PowerSeries.coeff m p2C_fser)) ∧
    p2C_fser = PowerSeries.log ℚ[X] - (p2C_Fser.subst p2C_xiQ : ℚ[X]⟦X⟧) := by
  have hmom : ∀ n : ℕ, 1 ≤ n → (1 - RatFunc.X : RatFunc ℚ) ^ n * p2C_iota (exAE_B n) =
      (Nat.choose (2 * n) n : RatFunc ℚ) / 2 +
        ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : RatFunc ℚ) *
          p2C_iota (exAE_q m) := by
    intro n hn
    have : NeZero (2 * n) := ⟨by omega⟩
    rw [← p2C_BV_stable (2 * n) n hn le_rfl, (p2C_trace_to_torus (2 * n) n).2,
      Nat.centralBinom_eq_two_mul_choose]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hm
    rw [exAH_torus_stab m (2 * n) hm1 (by omega), p2C_iota_eq]
  refine ⟨fun n hn L _ hL ↦ p2C_BV_stable L n hn hL, fun n hn ↦ ⟨hmom n hn, fun b hb ↦ ?_⟩,
    ⟨rfl, rfl⟩, fun n L _ hL ↦ p2C_canonical L n hL, fun m L _ hL ↦ p2S_f_stable L m hL,
    p2C_ftransform⟩
  exact mul_left_cancel₀ (pow_ne_zero n p2C_one_sub_y_ne_zero) (hb.trans (hmom n hn).symm)

end

end Ising3D
