import Ising.PaperII.Pressure.LeeYang.Fixed
import Ising.PaperII.Pressure.LeeYang.Limit

set_option autoImplicit false

/-!
# Paper II, stage P2W: the trace over `A_V` at a complex argument

(eq:invariant-magnetization) and (eq:response-trace), sections 5.3 and 6.1. Stage P2E identifies
the sum over the zeros `p2E_trace L K ξ = V⁻¹ Σ_j (1 - ξ α_j)⁻¹` with the value of the series
`𝒯_V(ξ, y) = V⁻¹ Tr_{A_V/E}((1 - ξα)⁻¹) ∈ ℚ(y)⟦ξ⟧` (`p2C_TV L`) at `y = e^{-4K}` for real `ξ`
with `|ξ| ≤ ξ₀` (`p2E_trace_eq_TV`). The limit (eq:trace-limit) is taken at complex arguments
(`p2E_trace_limit`). This file proves the identification on the closed complex disk `|ξ| ≤ ξ₀`,
`ξ₀ = (1 - y)/4`, and states the limit for the traces over `A_V` themselves.

* `p2W_traceC L K ξ = V⁻¹ Σ_j (1 - ξ α_j)⁻¹` at a complex `ξ`; at a real point it is
  `p2E_trace L K ξ` (`p2W_traceC_ofReal`), at `ξ = ξ₀ w` it is the resolvent `p2E_resC L K w` of
  the folded zeros (`p2W_resC_eq_traceC`);
* `p2W_eval_complex`: evaluation of a rational function of `ℚ(y)` at a real point, in `ℝ` and
  in `ℂ`;
* `p2W_trace_complex`: the identification;
* `p2W_trace_complex_limit`: (eq:trace-limit) for the traces over `A_V`.
-/

open Filter Topology

namespace Ising3D

noncomputable section

/-- The normalized trace `V⁻¹ Σ_j (1 - ξ α_j)⁻¹` of (eq:response-trace) at `y = e^{-4K}` and a
complex argument `ξ`, through the zeros `r_j` of `Q_V(·, y)`, `α_j = (2 + r_j + r_j⁻¹)/(1 - y)`. -/
def p2W_traceC (L : ℕ) [NeZero L] (K : ℝ) (ξ : ℂ) : ℂ :=
  ((exAH_zeros L K).map fun ζ ↦ (1 - ξ * (p2E_alpha K ζ : ℂ))⁻¹).sum / (L : ℂ) ^ 3

/-- At a real argument the complex trace is the real trace `p2E_trace` of stage P2E. -/
theorem p2W_traceC_ofReal (L : ℕ) [NeZero L] (K ξ : ℝ) :
    p2W_traceC L K (ξ : ℂ) = (p2E_trace L K ξ : ℂ) := by
  have h : ((((exAH_zeros L K).map fun ζ ↦ (1 - ξ * p2E_alpha K ζ)⁻¹).sum : ℝ) : ℂ) =
      ((exAH_zeros L K).map fun ζ ↦ (1 - (ξ : ℂ) * (p2E_alpha K ζ : ℂ))⁻¹).sum := by
    rw [← Complex.ofRealHom_eq_coe, map_multiset_sum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun ζ _ ↦ ?_)
    simp
  rw [p2W_traceC, p2E_trace, ← h]
  push_cast
  rfl

/-- The resolvent of the folded zeros at a complex `w` is the trace at `ξ = ξ₀ w`, for `K ≠ 0`. -/
theorem p2W_resC_eq_traceC (L : ℕ) [NeZero L] (K : ℝ) (hK : K ≠ 0) (w : ℂ) :
    p2E_resC L K w = p2W_traceC L K ((exAE_d K : ℂ) * w) :=
  p2E_resC_eq_trace L K hK w

/-- The value of a rational function of `ℚ(y)` at a real point, computed in `ℂ`, is its value
computed in `ℝ`. -/
theorem p2W_eval_complex (r : RatFunc ℚ) (y : ℝ) :
    RatFunc.eval (algebraMap ℚ ℂ) (y : ℂ) r =
      ((RatFunc.eval (algebraMap ℚ ℝ) y r : ℝ) : ℂ) := by
  have h : ∀ p : Polynomial ℚ, p.eval₂ (algebraMap ℚ ℂ) (y : ℂ) =
      ((p.eval₂ (algebraMap ℚ ℝ) y : ℝ) : ℂ) := fun p ↦ by
    have h1 := Polynomial.hom_eval₂ p (algebraMap ℚ ℝ) Complex.ofRealHom y
    rw [Subsingleton.elim (Complex.ofRealHom.comp (algebraMap ℚ ℝ)) (algebraMap ℚ ℂ)] at h1
    exact h1.symm
  rw [RatFunc.eval, RatFunc.eval, h, h, Complex.ofReal_div]

/-- `ξ₀ = (1 - y)/4 > 0` for `K > 0`. -/
theorem p2W_d_pos (K : ℝ) (hK : 0 < K) : 0 < exAE_d K := by
  have hy1 : exAE_y K < 1 := by
    rw [exAE_y]
    exact Real.exp_lt_one_iff.2 (by linarith)
  rw [exAE_d]
  linarith

/-- The coefficients of `𝒯_V` at a real temperature: for `K > 0`, every `L` and every `n`, the
value at `y = e^{-4K}` of `[ξ^n] 𝒯_V ∈ ℚ(y)` is `2 B_{V,n}(y) = V⁻¹ Σ_j α_j^n`. -/
theorem p2W_eval_coeff_TV (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (n : ℕ) :
    RatFunc.eval (algebraMap ℚ ℝ) (exAE_y K) (PowerSeries.coeff n (p2C_TV L)) =
      2 * p2E_BV L K n := by
  have hy := pow_ne_zero n (p2E_one_sub_y_ne_zero K hK.ne')
  have hden : ((1 - Polynomial.X : Polynomial ℚ) ^ n).eval₂ (algebraMap ℚ ℝ) (exAE_y K) =
      (1 - exAE_y K) ^ n := by
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X]
  have h2 : (2 : RatFunc ℚ) * p2C_BV L n =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (2 * p2E_BVnum L n) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) ((1 - Polynomial.X) ^ n) := by
    rw [p2E_BV_eq_div, map_mul, map_ofNat, mul_div_assoc]
  rw [p2E_coeff_TV, h2, p2E_ratEval_div _ _ _ (by rwa [hden]), hden, Polynomial.eval₂_mul,
    p2E_BVnum_eval L K hK n, Polynomial.eval₂_ofNat]
  field_simp

/-- **The sum over the zeros is the trace over `A_V`, at complex `ξ`**
((eq:invariant-magnetization), (eq:response-trace)). For `K > 0` (`0 < y < 1`), every `L` and every
complex `ξ` with `|ξ| ≤ ξ₀ = (1 - y)/4`:

1. no factor `1 - ξ α_j` vanishes;
2. the series `𝒯_V(ξ, y) = V⁻¹ Tr_{A_V/E}((1 - ξα)⁻¹) ∈ ℚ(y)⟦ξ⟧` of stage P2C, with its
   coefficients evaluated at `y = e^{-4K}`, converges to `V⁻¹ Σ_j (1 - ξ α_j)⁻¹`.

For real `ξ` this is `p2E_trace_eq_TV`. -/
theorem p2W_trace_complex (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (ξ : ℂ)
    (hξ : ‖ξ‖ ≤ exAE_d K) :
    (∀ ζ ∈ exAH_zeros L K, 1 - ξ * (p2E_alpha K ζ : ℂ) ≠ 0) ∧
      HasSum (fun n : ℕ ↦ RatFunc.eval (algebraMap ℚ ℂ) (exAE_y K : ℂ)
        (PowerSeries.coeff n (p2C_TV L)) * ξ ^ n) (p2W_traceC L K ξ) := by
  have hd := p2W_d_pos K hK
  have hd' : (exAE_d K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  have hw : ‖ξ / (exAE_d K : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le, div_le_one hd]
    exact hξ
  have hξw : (exAE_d K : ℂ) * (ξ / exAE_d K) = ξ := mul_div_cancel₀ ξ hd'
  constructor
  · intro ζ hζ
    have h1 := p2E_no_pole L K hK.le (ξ / exAE_d K) hw ζ hζ
    rw [← p2E_d_mul_alpha K hK.ne' ζ] at h1
    push_cast at h1
    rwa [← mul_assoc, mul_comm (ξ / (exAE_d K : ℂ)), hξw] at h1
  · have h1 := p2E_resC_hasSum L K hK.le (ξ / exAE_d K) hw
    rw [p2W_resC_eq_traceC L K hK.ne', hξw] at h1
    refine h1.congr_fun fun n ↦ ?_
    rw [p2W_eval_complex, p2W_eval_coeff_TV L K hK, p2E_mom_eq_BV L K hK.ne', div_pow]
    have hdn : (exAE_d K : ℂ) ^ n ≠ 0 := pow_ne_zero n hd'
    push_cast
    field_simp

/-- **(eq:trace-limit) for the traces over `A_V`.** For `K > 0`, along every sequence of sides
`ℓ_j → ∞` and every `r < 1`, the sums of the series `𝒯_V(ξ, y) = V⁻¹ Tr_{A_V/E}((1 - ξα)⁻¹)` of
stage P2C, with coefficients evaluated at `y = e^{-4K}`, at `ξ = ξ₀ w` converge uniformly on the
closed complex disk `|w| ≤ r` to `1 + 2 ℬ(ξ₀ w, y)`, `ℬ(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n`. -/
theorem p2W_trace_complex_limit (K : ℝ) (hK : 0 < K) (ℓ : ℕ → ℕ) [∀ j, NeZero (ℓ j)]
    (hℓ : Tendsto ℓ atTop atTop) (r : ℝ) (hr : r < 1) :
    TendstoUniformlyOn (fun (j : ℕ) (w : ℂ) ↦ ∑' n : ℕ,
        RatFunc.eval (algebraMap ℚ ℂ) (exAE_y K : ℂ) (PowerSeries.coeff n (p2C_TV (ℓ j))) *
          ((exAE_d K : ℂ) * w) ^ n)
      (fun w : ℂ ↦ 1 + 2 * ∑' n : ℕ, ((Polynomial.aeval (exAE_y K) (exAE_B (n + 1)) : ℝ) : ℂ) *
        ((exAE_d K : ℂ) * w) ^ (n + 1)) atTop (Metric.closedBall 0 r) := by
  have hd := p2W_d_pos K hK
  have hball : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ‖w‖ < 1 := fun w hw ↦
    (mem_closedBall_zero_iff.1 hw).trans_lt hr
  have h1 := (p2E_trace_limit K hK.le ℓ hℓ r hr).1
  refine (h1.congr (Eventually.of_forall fun j w hw ↦ ?_)).congr_right fun w hw ↦
    (p2E_trace_limit_eq K hK.le w (hball w hw)).2
  have h2 : ‖(exAE_d K : ℂ) * w‖ ≤ exAE_d K := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
    exact mul_le_of_le_one_right hd.le (hball w hw).le
  simp only
  rw [(p2W_trace_complex (ℓ j) K hK _ h2).2.tsum_eq, p2W_resC_eq_traceC (ℓ j) K hK.ne']

end

end Ising3D
