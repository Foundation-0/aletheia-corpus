import Ising.PaperII.Pressure.LeeYang.Magnetization
import Ising.PaperII.Arithmetic.CyclotomicNorms.Fixed
import Ising.PaperII.Arithmetic.FoldedAlgebra.Series

/-!
# Stage P2E: the field response before specialization, and the trace over `A_V`

Paper II: the clause "the logarithmic derivative of `R_V` belongs to `E(ξ)`" of section 5.3
(`05-zero-field.tex`, lines 260-261) and the clause "the first derivative belongs to `uE(ξ)` and
the second to `E(ξ)` before specialization" of section 6.1 (`06-magnetic-field.tex`, lines
64-66), stated in the field `E(t)`, `E = ℚ(y)`, of stage P2B; and the comparison of the real
quantities `p2E_BV`, `p2E_trace` of this stage with the traces over the algebra `A_V` of stage
P2C (`05`, lines 251-267).

In `E(t) = RatFunc (RatFunc ℚ)`: `σ = p2B_sigma`, `u = p2B_u`, `ξ = p2B_xi p2B_yc`,
`∂_ξ = p2B_dxi p2B_yc`, `∂_h = p2B_dh = -2t ∂_t`, `E(ξ) = p2B_xiField p2B_yc`,
`R_V = p2B_RV L`, with `p2B_yc = 1 - y`.

* `p2E_logDeriv_RV_mem`: `∂_ξ R_V/R_V ∈ E(ξ)`;
* `p2E_magE`, `p2E_TE`: the rational functions `1 - (2/V) t ∂_t Q_V/Q_V` and
  `1 - (2ξ/V) ∂_ξ R_V/R_V`;
* `p2E_magE_eq`, `p2E_TE_mem`, `p2E_dh_magE`, `p2E_response_mem`: (eq:finite-field-response)
  in `E(t)` and the two memberships;
* `p2E_BVnum`, `p2E_BV_eq_eval`, `p2E_mom_eq_eval`: the value of `(2V)⁻¹ Tr(α^n)` at
  `y = e^{-4K}` is `p2E_BV L K n`, and `m_{V,n}(y) = 2 ξ₀^n B_{V,n}(y)`;
* `p2E_trace_hasSum_BV`, `p2E_trace_eq_TV`: the real trace `p2E_trace` is the sum of the series
  `𝒯_V = V⁻¹ Tr((1 - ξα)⁻¹)` of stage P2C.
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### Memberships in `E(ξ)` -/

/-- **`∂_ξ R_V/R_V ∈ E(ξ)`** (`05`, lines 260-261): the logarithmic derivative of `R_V` belongs
to the fixed field `E(ξ)` of spin reversal. -/
theorem p2E_logDeriv_RV_mem (L : ℕ) [NeZero L] :
    p2B_dxi p2B_yc (p2B_RV L) / p2B_RV L ∈ p2B_xiField p2B_yc := by
  exact div_mem (p2B_dxi_mem_xiField p2B_yc _ (p2B_RV_mem L)) (p2B_RV_mem L)

/-- The magnetization per spin before specialization: the rational function
`1 - (2/V) t ∂_t Q_V(t, y)/Q_V(t, y) ∈ E(t)` of (eq:model-magnetization). Its formula at
`y = e^{-4K}`, `t = e^{-2h}` is the one of `p2E_mag_eq_logDeriv`. -/
def p2E_magE (L : ℕ) [NeZero L] : RatFunc (RatFunc ℚ) :=
  1 - 2 / (L : RatFunc (RatFunc ℚ)) ^ 3 *
    (RatFunc.X * algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (derivative (p2B_QV L)) /
      algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2B_QV L))

/-- The normalized trace before specialization, in the form
`1 - (2ξ/V) ∂_ξ R_V/R_V ∈ E(t)` of (eq:invariant-magnetization). -/
def p2E_TE (L : ℕ) [NeZero L] : RatFunc (RatFunc ℚ) :=
  1 - 2 * p2B_xi p2B_yc / (L : RatFunc (RatFunc ℚ)) ^ 3 *
    (p2B_dxi p2B_yc (p2B_RV L) / p2B_RV L)

/-- `𝒯_V ∈ E(ξ)`. -/
theorem p2E_TE_mem (L : ℕ) [NeZero L] : p2E_TE L ∈ p2B_xiField p2B_yc := by
  have h2 : (2 : RatFunc (RatFunc ℚ)) ∈ p2B_xiField p2B_yc := by
    have h := natCast_mem (p2B_xiField p2B_yc) 2
    rwa [Nat.cast_ofNat] at h
  exact sub_mem (one_mem _) (mul_mem (div_mem
    (mul_mem h2 (IntermediateField.mem_adjoin_simple_self _ _))
    (pow_mem (natCast_mem _ L) 3)) (p2E_logDeriv_RV_mem L))

/-- The torus polynomial over `E = ℚ(y)` is not zero: it is monic in `t`. -/
theorem p2E_QV_ne_zero (L : ℕ) [NeZero L] : p2B_QV L ≠ 0 := by
  rw [p2B_QV]
  exact ((exAH_Q_monic L).map _).ne_zero

/-- `(1 + t) ∂_t (1 + t)^n = n (1 + t)^n` in `K(t)`. -/
theorem p2E_deriv_one_add_pow (K : Type*) [Field K] (n : ℕ) :
    (1 + RatFunc.X) * cubAX_abs_ratDeriv K ((1 + RatFunc.X : RatFunc K) ^ n) =
      (n : RatFunc K) * (1 + RatFunc.X) ^ n := by
  rcases n with _ | n
  · simp
  · rw [cubAX_abs_ratDeriv_pow_succ, p2B_deriv_one_add_X, pow_succ]
    ring

/-- **(eq:invariant-magnetization) in `E(t)`; first line of (eq:finite-field-response) before
specialization:** `1 - (2/V) t ∂_t Q_V/Q_V = u (1 - (2ξ/V) ∂_ξ R_V/R_V)`. -/
theorem p2E_magE_eq (L : ℕ) [NeZero L] : p2E_magE L = p2B_u (RatFunc ℚ) * p2E_TE L := by
  have hQ : algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2B_QV L) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (p2E_QV_ne_zero L)
  have h1 := p2B_one_add_X_ne_zero (RatFunc ℚ)
  have hL : (L : RatFunc (RatFunc ℚ)) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hR : p2B_RV L ≠ 0 := div_ne_zero hQ (pow_ne_zero _ h1)
  have hdR : (1 + RatFunc.X) * cubAX_abs_ratDeriv (RatFunc ℚ) (p2B_RV L) *
      algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2B_QV L) =
      p2B_RV L * ((1 + RatFunc.X) * algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ))
          (derivative (p2B_QV L)) - (L : RatFunc (RatFunc ℚ)) ^ 3 *
            algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2B_QV L)) := by
    have hprod : p2B_RV L * (1 + RatFunc.X) ^ (L ^ 3) =
        algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2B_QV L) := by
      rw [p2B_RV, div_mul_cancel₀ _ (pow_ne_zero _ h1)]
    have h2 := congrArg (cubAX_abs_ratDeriv (RatFunc ℚ)) hprod
    rw [cubAX_abs_ratDeriv_mul, cubAX_abs_ratDeriv_algebraMap] at h2
    have h3 := p2E_deriv_one_add_pow (RatFunc ℚ) (L ^ 3)
    push_cast at h3
    rw [← h2, ← hprod]
    generalize cubAX_abs_ratDeriv (RatFunc ℚ) ((1 + RatFunc.X) ^ (L ^ 3)) = DA at h3 ⊢
    generalize (1 + RatFunc.X : RatFunc (RatFunc ℚ)) ^ (L ^ 3) = A at h3 ⊢
    linear_combination (-(p2B_RV L) ^ 2) * h3
  have hxi : p2B_u (RatFunc ℚ) * p2B_xi p2B_yc * p2B_dxi p2B_yc (p2B_RV L) =
      RatFunc.X * cubAX_abs_ratDeriv (RatFunc ℚ) (p2B_RV L) := by
    have h4 := p2B_dh_eq_dxi p2B_yc p2B_yc_ne_zero (p2B_RV L)
    rw [p2B_dh_apply] at h4
    have h5 : (2 : RatFunc (RatFunc ℚ)) ≠ 0 := two_ne_zero
    apply mul_left_cancel₀ h5
    linear_combination h4
  have hT : p2B_u (RatFunc ℚ) * p2E_TE L = p2B_u (RatFunc ℚ) -
      2 / (L : RatFunc (RatFunc ℚ)) ^ 3 *
        (RatFunc.X * cubAX_abs_ratDeriv (RatFunc ℚ) (p2B_RV L) / p2B_RV L) := by
    rw [← hxi, p2E_TE]
    ring
  have hq : cubAX_abs_ratDeriv (RatFunc ℚ) (p2B_RV L) / p2B_RV L =
      algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (derivative (p2B_QV L)) /
        algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2B_QV L) -
          (L : RatFunc (RatFunc ℚ)) ^ 3 / (1 + RatFunc.X) := by
    rw [div_sub_div _ _ hQ h1, div_eq_div_iff hR (mul_ne_zero hQ h1)]
    linear_combination hdR
  rw [hT, mul_div_assoc, hq, p2E_magE, p2B_u]
  field_simp
  ring

/-- **(eq:finite-field-response), second line, before specialization:** with `∂_h = -2t ∂_t`
and `w = 1 - u²`, `∂_h (1 - (2/V) t ∂_t Q_V/Q_V) = w 𝒯_V - 2u² ξ ∂_ξ 𝒯_V` in `E(t)`. -/
theorem p2E_dh_magE (L : ℕ) [NeZero L] :
    p2B_dh (RatFunc ℚ) (p2E_magE L) = (1 - p2B_u (RatFunc ℚ) ^ 2) * p2E_TE L -
      2 * p2B_u (RatFunc ℚ) ^ 2 * p2B_xi p2B_yc * p2B_dxi p2B_yc (p2E_TE L) := by
  rw [p2E_magE_eq, p2B_dh_u_mul p2B_yc p2B_yc_ne_zero]

/-- **"The first derivative belongs to `uE(ξ)` and the second to `E(ξ)` before
specialization"** (`06`, lines 64-66), for the magnetization `1 - (2/V) t ∂_t Q_V/Q_V` and its
field derivative, `∂_h = -2t ∂_t`. -/
theorem p2E_response_mem (L : ℕ) [NeZero L] :
    (∃ b ∈ p2B_xiField p2B_yc, p2E_magE L = p2B_u (RatFunc ℚ) * b) ∧
      p2B_dh (RatFunc ℚ) (p2E_magE L) ∈ p2B_xiField p2B_yc := by
  refine ⟨⟨p2E_TE L, p2E_TE_mem L, p2E_magE_eq L⟩, ?_⟩
  have h2 : (2 : RatFunc (RatFunc ℚ)) ∈ p2B_xiField p2B_yc := by
    have h := natCast_mem (p2B_xiField p2B_yc) 2
    rwa [Nat.cast_ofNat] at h
  rw [p2E_dh_magE]
  exact sub_mem (mul_mem (p2B_w_mem p2B_yc p2B_yc_ne_zero) (p2E_TE_mem L))
    (mul_mem (mul_mem (mul_mem h2 (p2B_u_sq_mem p2B_yc p2B_yc_ne_zero))
      (IntermediateField.mem_adjoin_simple_self _ _))
      (p2B_dxi_mem_xiField p2B_yc _ (p2E_TE_mem L)))

/-! ### The traces over `A_V` at a real temperature -/

/-- The value of a quotient of polynomials at a point where the denominator does not vanish is
the quotient of the values. -/
theorem p2E_ratEval_div (p q : ℚ[X]) (y : ℝ) (hq : q.eval₂ (algebraMap ℚ ℝ) y ≠ 0) :
    RatFunc.eval (algebraMap ℚ ℝ) y
        (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) =
      p.eval₂ (algebraMap ℚ ℝ) y / q.eval₂ (algebraMap ℚ ℝ) y := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hq (by simp)
  have hq1 : algebraMap ℚ[X] (RatFunc ℚ) q ≠ 0 := RatFunc.algebraMap_ne_zero hq0
  have h1 : (RatFunc.denom (algebraMap ℚ[X] (RatFunc ℚ) p /
      algebraMap ℚ[X] (RatFunc ℚ) q)).eval₂ (algebraMap ℚ ℝ) y ≠ 0 := fun h0 ↦
    hq (eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (RatFunc.denom_div_dvd p q) h0)
  have h2 : (RatFunc.denom (algebraMap ℚ[X] (RatFunc ℚ) q)).eval₂ (algebraMap ℚ ℝ) y ≠ 0 := by
    rw [RatFunc.denom_algebraMap]
    simp
  have h3 := RatFunc.eval_mul (f := algebraMap ℚ ℝ) (a := y) h1 h2
  rw [div_mul_cancel₀ _ hq1, RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at h3
  rw [eq_div_iff hq]
  exact h3.symm

/-- The polynomial `(1 - y)^n B_{V,n}(y) = ½ binom(2n, n) + Σ_{m=1}^n binom(2n, n+m) q_{V,m}(y)`
of (eq:trace-to-torus), in `ℚ[y]`. -/
def p2E_BVnum (L : ℕ) [NeZero L] (n : ℕ) : ℚ[X] :=
  C ((Nat.centralBinom n : ℚ) / 2) +
    ∑ m ∈ Finset.Icc 1 n, C (Nat.choose (2 * n) (n + m) : ℚ) * exAH_qL L m

/-- `(2V)⁻¹ Tr(α^n) = p2E_BVnum L n/(1 - y)^n` in `ℚ(y)`. -/
theorem p2E_BV_eq_div (L : ℕ) [NeZero L] (n : ℕ) :
    p2C_BV L n = algebraMap ℚ[X] (RatFunc ℚ) (p2E_BVnum L n) /
      algebraMap ℚ[X] (RatFunc ℚ) ((1 - X) ^ n) := by
  have hy : (1 - RatFunc.X : RatFunc ℚ) ≠ 0 := p2B_one_sub_X_ne_zero ℚ
  have hden : algebraMap ℚ[X] (RatFunc ℚ) ((1 - X) ^ n) = (1 - RatFunc.X) ^ n := by
    rw [map_pow, map_sub, map_one, RatFunc.algebraMap_X]
  have hnum : algebraMap ℚ[X] (RatFunc ℚ) (p2E_BVnum L n) =
      (Nat.centralBinom n : RatFunc ℚ) / 2 + ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose (2 * n) (n + m) : RatFunc ℚ) * p2C_iotaQ (exAH_qL L m) := by
    rw [p2E_BVnum, map_add, map_sum, RatFunc.algebraMap_C, map_div₀, map_natCast, map_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, RatFunc.algebraMap_C, map_natCast]
    rfl
  rw [hden, hnum, eq_div_iff (pow_ne_zero n hy), ← (p2C_trace_to_torus L n).2, mul_comm]

/-- `1 - y ≠ 0` at `y = e^{-4K}` for `K ≠ 0`. -/
theorem p2E_one_sub_y_ne_zero (K : ℝ) (hK : K ≠ 0) : 1 - exAE_y K ≠ 0 := by
  intro h
  have h1 : Real.exp (-4 * K) = Real.exp 0 := by
    rw [Real.exp_zero]
    have h2 : exAE_y K = 1 := by linarith
    exact h2
  have h3 := Real.exp_injective h1
  exact hK (by linarith)

/-- The value of the polynomial `(1 - y)^n B_{V,n}` at `y = e^{-4K}`, `K > 0`, through the
zeros. -/
theorem p2E_BVnum_eval (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (n : ℕ) :
    (p2E_BVnum L n).eval₂ (algebraMap ℚ ℝ) (exAE_y K) =
      (1 - exAE_y K) ^ n * p2E_BV L K n := by
  have h1 := p2E_mom_bracket L K hK.le n
  rw [p2E_mom_eq_BV L K hK.ne' n, exAE_d, div_pow] at h1
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  have h2 : (p2E_BVnum L n).eval₂ (algebraMap ℚ ℝ) (exAE_y K) =
      (Nat.centralBinom n : ℝ) / 2 + ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose (2 * n) (n + m) : ℝ) * aeval (exAE_y K) (exAH_qL L m) := by
    rw [p2E_BVnum, eval₂_add, eval₂_C, eval₂_finsetSum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [eval₂_mul, eval₂_C, aeval_def]
      simp
  rw [h2]
  field_simp at h1
  linarith

/-- **The coefficient `B_{V,n}(y) = (2V)⁻¹ Tr_{A_V/E}(α^n)` at a real temperature.** For `K > 0`
(`0 < y < 1`), every `L` and every `n`, the value at `y = e^{-4K}` of the rational function
`p2C_BV L n ∈ ℚ(y)` is `p2E_BV L K n = (2V)⁻¹ Σ_j α_j^n`. -/
theorem p2E_BV_eq_eval (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (n : ℕ) :
    RatFunc.eval (algebraMap ℚ ℝ) (exAE_y K) (p2C_BV L n) = p2E_BV L K n := by
  have hy := pow_ne_zero n (p2E_one_sub_y_ne_zero K hK.ne')
  have hden : ((1 - X : ℚ[X]) ^ n).eval₂ (algebraMap ℚ ℝ) (exAE_y K) = (1 - exAE_y K) ^ n := by
    rw [eval₂_pow, eval₂_sub, eval₂_one, eval₂_X]
  rw [p2E_BV_eq_div, p2E_ratEval_div _ _ _ (by rwa [hden]), hden, p2E_BVnum_eval L K hK n,
    mul_div_cancel_left₀ _ hy]

/-- **`m_{V,n}(y) = 2 ξ₀^n B_{V,n}(y)`** (eq:finite-fourier-coefficient), with `B_{V,n}` the
trace over `A_V` of stage P2C, for `K > 0`, every `L` and every `n`. -/
theorem p2E_mom_eq_eval (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (n : ℕ) :
    p2E_mom L K n =
      2 * exAE_d K ^ n * RatFunc.eval (algebraMap ℚ ℝ) (exAE_y K) (p2C_BV L n) := by
  rw [p2E_BV_eq_eval L K hK, p2E_mom_eq_BV L K hK.ne']

/-- The expansion of the trace in `ξ`: for `K > 0`, every `L` and `|ξ| ≤ ξ₀`,
`𝒯_V(ξ, y) = Σ_{n ≥ 0} 2 B_{V,n}(y) ξ^n` (the term `n = 0` is `1`). -/
theorem p2E_trace_hasSum_BV (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (ξ : ℝ)
    (hξ : |ξ| ≤ exAE_d K) :
    HasSum (fun n : ℕ ↦ 2 * p2E_BV L K n * ξ ^ n) (p2E_trace L K ξ) := by
  have hy1 : exAE_y K < 1 := by
    rw [exAE_y]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hd : 0 < exAE_d K := by
    rw [exAE_d]
    linarith
  have hw : |ξ / exAE_d K| ≤ 1 := by
    rw [abs_div, abs_of_pos hd, div_le_one hd]
    exact hξ
  have h1 := p2E_res_hasSum L K hK.le (ξ / exAE_d K) hw
  rw [← p2E_trace_eq_res L K hK.ne', mul_div_cancel₀ ξ hd.ne'] at h1
  have hf : (fun n : ℕ ↦ 2 * p2E_BV L K n * ξ ^ n) =
      fun n : ℕ ↦ p2E_mom L K n * (ξ / exAE_d K) ^ n := by
    funext n
    have hdn : exAE_d K ^ n ≠ 0 := pow_ne_zero n hd.ne'
    rw [p2E_mom_eq_BV L K hK.ne', div_pow]
    field_simp
  rw [hf]
  exact h1

/-- The coefficients of the normalized trace of stage P2C: `[ξ^n] 𝒯_V = 2 B_{V,n}` for every
`n ≥ 0` (`2 B_{V,0} = 1`). -/
theorem p2E_coeff_TV (L : ℕ) [NeZero L] (n : ℕ) :
    PowerSeries.coeff n (p2C_TV L) = 2 * p2C_BV L n := by
  rw [(p2C_response_trace L).1, (p2C_foldseries L).2.1, map_add, PowerSeries.coeff_smul,
    PowerSeries.coeff_mk, PowerSeries.coeff_one, smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 := (p2C_trace_to_torus L 0).2
    rw [pow_zero, one_mul] at h0
    rw [h0]
    simp
  · have hn0 : n ≠ 0 := by omega
    simp [hn0]

/-- **The real trace is the trace over `A_V`** ((eq:invariant-magnetization), last member, and
(eq:response-trace)). For `K > 0` (`0 < y < 1`), every `L` and real `|ξ| ≤ ξ₀`, the series
`𝒯_V(ξ, y) = V⁻¹ Tr((1 - ξα)⁻¹) ∈ ℚ(y)⟦ξ⟧` of stage P2C, with its coefficients evaluated at
`y = e^{-4K}`, converges to `p2E_trace L K ξ = V⁻¹ Σ_j (1 - ξ α_j)⁻¹`. -/
theorem p2E_trace_eq_TV (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (ξ : ℝ)
    (hξ : |ξ| ≤ exAE_d K) :
    HasSum (fun n : ℕ ↦ RatFunc.eval (algebraMap ℚ ℝ) (exAE_y K)
      (PowerSeries.coeff n (p2C_TV L)) * ξ ^ n) (p2E_trace L K ξ) := by
  have hf : ∀ n : ℕ, RatFunc.eval (algebraMap ℚ ℝ) (exAE_y K)
      (PowerSeries.coeff n (p2C_TV L)) = 2 * p2E_BV L K n := by
    intro n
    have hy := pow_ne_zero n (p2E_one_sub_y_ne_zero K hK.ne')
    have hden : ((1 - X : ℚ[X]) ^ n).eval₂ (algebraMap ℚ ℝ) (exAE_y K) =
        (1 - exAE_y K) ^ n := by
      rw [eval₂_pow, eval₂_sub, eval₂_one, eval₂_X]
    have h2 : (2 : RatFunc ℚ) * p2C_BV L n =
        algebraMap ℚ[X] (RatFunc ℚ) (2 * p2E_BVnum L n) /
          algebraMap ℚ[X] (RatFunc ℚ) ((1 - X) ^ n) := by
      rw [p2E_BV_eq_div, map_mul, map_ofNat, mul_div_assoc]
    rw [p2E_coeff_TV, h2, p2E_ratEval_div _ _ _ (by rwa [hden]), hden, eval₂_mul,
      p2E_BVnum_eval L K hK n, eval₂_ofNat]
    field_simp
  simp only [hf]
  exact p2E_trace_hasSum_BV L K hK ξ hξ

end

end Ising3D
