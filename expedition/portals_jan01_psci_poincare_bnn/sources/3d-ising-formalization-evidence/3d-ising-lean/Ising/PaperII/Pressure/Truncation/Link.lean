import Ising.PaperII.Pressure.LeeYang.Fixed
import Ising.PaperII.Supplements.Connections.Glue

/-!
# Stage P2F: the `ξ`-expansion of the normalized trace `𝒯_V ∈ E(ξ)`

Paper II, (eq:invariant-magnetization) and (eq:response-trace), `E = ℚ(y)`. Stage P2E defines the
normalized trace before specialization as the rational function
`p2E_TE L = 1 - (2ξ/V) ∂_ξ R_V/R_V ∈ E(ξ)`; stage P2C defines it as the power series
`p2C_TV L = V⁻¹ Tr((1 - ξα)⁻¹) ∈ E⟦ξ⟧`, the trace over `A_V`. This file proves that the second is
the expansion of the first at `ξ = 0`:

* `p2F_TE_eq`: with `N = Nm(1 - ξα) ∈ E[ξ]`, `N(0) = 1`, the element `p2E_TE L` is the quotient of
  the polynomials `N - V⁻¹ ξ N'` and `N` at `ξ`, and `p2C_TV L · N = N - V⁻¹ ξ N'` in `E⟦ξ⟧`;
* `p2F_TE_expansion`: for every representation `p2E_TE L = P(ξ)/D(ξ)` by polynomials
  `P, D ∈ E[ξ]`, `D ≠ 0`, one has `p2C_TV L · D = P` in `E⟦ξ⟧`.
-/

open Polynomial

open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

/-- The Leibniz rule for a derivation of a field over `ℤ`. -/
theorem p2F_der_mul {F : Type*} [Field F] (d : p2B_ZDer F) (a b : F) :
    d (a * b) = a * d b + b * d a := by
  rw [d.leibniz, smul_eq_mul, smul_eq_mul]

/-- The power rule for a derivation of a field over `ℤ`. -/
theorem p2F_der_pow {F : Type*} [Field F] (d : p2B_ZDer F) (a : F) (n : ℕ) :
    d (a ^ n) = n * a ^ (n - 1) * d a := by
  rw [d.leibniz_pow, smul_eq_mul, nsmul_eq_mul, mul_assoc]

/-- `∂_ξ p(ξ) = p'(ξ)` in `E(t)` for a polynomial `p ∈ E[ξ]`. -/
theorem p2F_dxi_aeval (p : (RatFunc ℚ)[X]) :
    p2B_dxi p2B_yc (aeval (p2B_xi p2B_yc) p) = aeval (p2B_xi p2B_yc) (derivative p) := by
  have hC : ∀ a : RatFunc ℚ, p2B_dxi p2B_yc (RatFunc.C a) = 0 := fun a ↦ p2B_dxi_C p2B_yc a
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, derivative_add, map_add]
  | monomial n a =>
    rw [aeval_monomial, p2F_der_mul, p2F_der_pow, p2B_dxi_xi p2B_yc p2B_yc_ne_zero,
      RatFunc.algebraMap_eq_C, hC, derivative_monomial, aeval_monomial,
      RatFunc.algebraMap_eq_C, map_mul, map_natCast]
    ring

/-- `Nm(1 - ξα) = R_V²` at `ξ = (1 - y) t/(1 + t)²`, in `E(t)`. -/
theorem p2F_normPoly_xi (L : ℕ) [NeZero L] :
    aeval (p2B_xi p2B_yc) (p2C_normPoly L) = p2B_RV L ^ 2 := by
  have h := p2Z_fold_norm_xiField L
  rw [p2C_norm_eq_aeval] at h
  have h2 : ((aeval (IntermediateField.AdjoinSimple.gen (RatFunc ℚ) (p2B_xi p2B_yc))
    (p2C_normPoly L) : p2B_xiField p2B_yc) : RatFunc (RatFunc ℚ)) =
    aeval (p2B_xi p2B_yc) (p2C_normPoly L) :=
    (aeval_algHom_apply (p2B_xiField p2B_yc).val _ _).symm
  rw [← h2, h, p2B_RV, div_pow, ← pow_mul, mul_comm (L ^ 3) 2]

/-- `R_V ≠ 0` in `E(t)`. -/
theorem p2F_RV_ne_zero (L : ℕ) [NeZero L] : p2B_RV L ≠ 0 :=
  div_ne_zero (RatFunc.algebraMap_ne_zero (p2E_QV_ne_zero L))
    (pow_ne_zero _ (p2B_one_add_X_ne_zero (RatFunc ℚ)))

/-- **The normalized trace as a quotient of polynomials in `ξ`, and its expansion.** With
`N = Nm(1 - ξα) ∈ E[ξ]` (`p2C_normPoly L`, `N(0) = 1`) and `V = L³`:
`1 - (2ξ/V) ∂_ξ R_V/R_V = (N - V⁻¹ ξ N')(ξ)/N(ξ)` in `E(t)`, and the power series
`𝒯_V = V⁻¹ Tr((1 - ξα)⁻¹)` of stage P2C satisfies `𝒯_V · N = N - V⁻¹ ξ N'` in `E⟦ξ⟧`. -/
theorem p2F_TE_eq (L : ℕ) [NeZero L] :
    (p2C_normPoly L).coeff 0 = 1 ∧ aeval (p2B_xi p2B_yc) (p2C_normPoly L) ≠ 0 ∧
    p2E_TE L = aeval (p2B_xi p2B_yc)
        (p2C_normPoly L - C ((L : RatFunc ℚ) ^ 3)⁻¹ * X * derivative (p2C_normPoly L)) /
      aeval (p2B_xi p2B_yc) (p2C_normPoly L) ∧
    p2C_TV L * ((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) =
      ((p2C_normPoly L - C ((L : RatFunc ℚ) ^ 3)⁻¹ * X * derivative (p2C_normPoly L) :
        (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) := by
  have hR := p2F_RV_ne_zero L
  have hV := p2C_V_ne_zero L
  refine ⟨p2C_normPoly_coeff_zero L, ?_, ?_, ?_⟩
  · rw [p2F_normPoly_xi]
    exact pow_ne_zero 2 hR
  · have h1 := p2F_dxi_aeval (p2C_normPoly L)
    rw [p2F_normPoly_xi, p2F_der_pow] at h1
    have h2 : aeval (p2B_xi p2B_yc) (C ((L : RatFunc ℚ) ^ 3)⁻¹ : (RatFunc ℚ)[X]) =
        ((L : RatFunc (RatFunc ℚ)) ^ 3)⁻¹ := by
      rw [aeval_C, map_inv₀, map_pow, map_natCast]
    rw [map_sub, map_mul, map_mul, aeval_X, h2, ← h1, p2F_normPoly_xi, p2E_TE]
    have hL : (L : RatFunc (RatFunc ℚ)) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    push_cast
    field_simp
  · have hd := p2C_normPoly_deriv L
    have hB : (2 : RatFunc ℚ) • p2C_BVser L = PowerSeries.C ((L : RatFunc ℚ) ^ 3)⁻¹ *
        (PowerSeries.X * PowerSeries.mk fun n ↦
          Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_alpha L ^ (n + 1))) := by
      rw [(p2C_foldseries L).2.1]
      ext n
      rw [PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, smul_eq_mul]
      rcases n with _ | n
      · simp
      · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, p2C_BV]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        field_simp
    rw [(p2C_response_trace L).1, hB, coe_sub, coe_mul, coe_mul, coe_C, coe_X,
      ← PowerSeries.derivative_coe, hd]
    ring

/-- `ξ` is transcendental over `E`: a polynomial in `E[ξ]` vanishing at `ξ` is zero. -/
theorem p2F_xi_transcendental : Transcendental (RatFunc ℚ) (p2B_xi p2B_yc) := by
  refine RatFunc.transcendental_of_ne_C _ ?_
  rintro ⟨a, ha⟩
  have h1 := p2B_dxi_xi p2B_yc p2B_yc_ne_zero
  rw [ha, p2B_dxi_C] at h1
  exact zero_ne_one h1

/-- **The expansion at `ξ = 0` of the rational function `𝒯_V ∈ E(ξ)` is the trace over `A_V`.**
For every representation `1 - (2ξ/V) ∂_ξ R_V/R_V = P(ξ)/D(ξ)` with `P, D ∈ E[ξ]`, `D ≠ 0`, the
power series `𝒯_V = V⁻¹ Tr((1 - ξα)⁻¹) ∈ E⟦ξ⟧` satisfies `𝒯_V · D = P`; and there is a
representation with `D(0) = 1`. -/
theorem p2F_TE_expansion (L : ℕ) [NeZero L] :
    (∃ P D : (RatFunc ℚ)[X], D.coeff 0 = 1 ∧
      p2E_TE L = aeval (p2B_xi p2B_yc) P / aeval (p2B_xi p2B_yc) D) ∧
    ∀ P D : (RatFunc ℚ)[X], D ≠ 0 →
      p2E_TE L = aeval (p2B_xi p2B_yc) P / aeval (p2B_xi p2B_yc) D →
      p2C_TV L * (D : (RatFunc ℚ)⟦X⟧) = (P : (RatFunc ℚ)⟦X⟧) := by
  obtain ⟨h0, h1, h2, h3⟩ := p2F_TE_eq L
  refine ⟨⟨_, _, h0, h2⟩, fun P D hD hPD ↦ ?_⟩
  have hinj := transcendental_iff_injective.1 p2F_xi_transcendental
  have hD' : aeval (p2B_xi p2B_yc) D ≠ 0 := fun h ↦ hD (hinj (by rw [h, map_zero]))
  rw [h2, div_eq_div_iff h1 hD', ← map_mul, ← map_mul] at hPD
  have h4 := congrArg (fun p : (RatFunc ℚ)[X] ↦ (p : (RatFunc ℚ)⟦X⟧)) (hinj hPD)
  simp only [coe_mul] at h4
  have hN : ((p2C_normPoly L : (RatFunc ℚ)[X]) : (RatFunc ℚ)⟦X⟧) ≠ 0 := by
    intro h
    have h5 := p2C_normPoly_constantCoeff L
    rw [h, map_zero] at h5
    exact zero_ne_one h5
  refine mul_right_cancel₀ hN ?_
  rw [← h4, ← h3]
  ring

end Ising3D
