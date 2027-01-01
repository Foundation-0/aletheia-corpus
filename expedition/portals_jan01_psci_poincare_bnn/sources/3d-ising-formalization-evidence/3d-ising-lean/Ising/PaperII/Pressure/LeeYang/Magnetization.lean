import Ising.PaperII.Pressure.LeeYang.Pressure

/-!
# Stage P2E: the finite-volume magnetization through the folded zeros

Paper II, section 5.3 (`05-zero-field.tex`, lines 243-295): (eq:invariant-magnetization),
(eq:magfinite), (eq:moment-resolvent); section 6.1 (`06-magnetic-field.tex`, lines 56-68):
(eq:finite-field-response); section 6.5 (lines 342-350): the first line of (eq:trace-limit).

Every statement holds for every periodic cube (odd side included) and every real field, zero
field included, because all folded zeros satisfy `λ_j < 1` at finite volume.

* `p2E_res_denominator_pos`, `p2E_no_pole`: `1 - w λ_j > 0` for real `w ≤ 1`, and
  `1 - w λ_j ≠ 0` for complex `|w| ≤ 1`;
* `p2E_res_hasSum`, `p2E_resC_hasSum`, `p2E_trace_series`, `p2E_trace_limit_one`: the first
  line of (eq:trace-limit), `𝒯_V(ξ₀ w, y) = 1 + Σ_{n ≥ 1} m_{V,n}(y) w^n`;
* `p2E_hasDerivAt_psi_res`, `p2E_mag_eq_res`: `∂_h ψ_V = tanh h · V⁻¹ Σ_j (1 - w λ_j)⁻¹`;
* `p2E_magfinite`: (eq:magfinite) at every real `h`;
* `p2E_res_le`, `p2E_moment_resolvent`: (eq:moment-resolvent);
* `p2E_hasDerivAt_xi`, `p2E_hasDerivAt_tanh`, `p2E_deriv_RV`, `p2E_RV_sq`, `p2E_RV_pos`,
  `p2E_trace_eq_logDeriv`, `p2E_invariant_magnetization`, `p2E_logDeriv_RV_fixed`:
  (eq:invariant-magnetization) and the membership of the logarithmic derivative of `R_V` in
  `E(ξ)`;
* `p2E_response_real`: at `t = e^{-2h}` the expression of (eq:response-positive) is
  `∂_h ψ_V`;
* `p2E_field_response_one`, `p2E_hasDerivAt_trace`, `p2E_field_response_two`:
  (eq:finite-field-response).
-/

open Polynomial MeasureTheory Filter Topology

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The resolvent of the folded zeros -/

/-- For `K ≥ 0` and real `w ≤ 1` (in particular `0 ≤ w ≤ 1`, the value `w = 1` included) every
denominator `1 - w λ_j` is positive: the trace `𝒯_V(ξ₀ w, y)` is regular there. -/
theorem p2E_res_denominator_pos (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (w : ℝ)
    (hw1 : w ≤ 1) : ∀ ζ ∈ exAH_zeros L K, 0 < 1 - w * exAH_fold ζ := by
  intro ζ hζ
  obtain ⟨h0, h1⟩ := p2E_fold_mem_Ico L K hK ζ hζ
  have h2 : w * exAH_fold ζ ≤ 1 * exAH_fold ζ := mul_le_mul_of_nonneg_right hw1 h0
  linarith

/-- **No pole in the closed unit disk** (`06`, lines 345-347): for `K ≥ 0` and complex
`|w| ≤ 1`, no denominator `1 - w λ_j` of the trace `𝒯_V(ξ₀ w, y)` vanishes. -/
theorem p2E_no_pole (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ∀ ζ ∈ exAH_zeros L K, 1 - w * (exAH_fold ζ : ℂ) ≠ 0 := by
  intro ζ hζ h0
  obtain ⟨hl0, hl1⟩ := p2E_fold_mem_Ico L K hK ζ hζ
  have h1 : w * (exAH_fold ζ : ℂ) = 1 := (sub_eq_zero.1 h0).symm
  have h2 : ‖w * (exAH_fold ζ : ℂ)‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0] at h2
  have h3 : ‖w‖ * exAH_fold ζ ≤ 1 * exAH_fold ζ := mul_le_mul_of_nonneg_right hw hl0
  linarith

/-- The moment `m_{V,n}(y)` as a complex number. -/
theorem p2E_mom_ofReal (L : ℕ) [NeZero L] (K : ℝ) (n : ℕ) :
    (p2E_mom L K n : ℂ) =
      ((exAH_zeros L K).map fun ζ ↦ (exAH_fold ζ : ℂ) ^ n).sum / (L : ℂ) ^ 3 := by
  have h : ((((exAH_zeros L K).map fun ζ ↦ exAH_fold ζ ^ n).sum : ℝ) : ℂ) =
      ((exAH_zeros L K).map fun ζ ↦ (exAH_fold ζ : ℂ) ^ n).sum := by
    rw [← Complex.ofRealHom_eq_coe, map_multiset_sum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun ζ _ ↦ ?_)
    simp
  rw [p2E_mom, ← h]
  push_cast
  rfl

/-- The moment series of the resolvent: for `K ≥ 0` and real `|w| ≤ 1`,
`V⁻¹ Σ_j (1 - w λ_j)⁻¹ = Σ_{n ≥ 0} m_{V,n}(y) w^n`. -/
theorem p2E_res_hasSum (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (w : ℝ) (hw : |w| ≤ 1) :
    HasSum (fun n : ℕ ↦ p2E_mom L K n * w ^ n) (p2E_res L K w) := by
  have h1 : ∀ ζ ∈ exAH_zeros L K,
      HasSum (fun n : ℕ ↦ (w * exAH_fold ζ) ^ n) (1 - w * exAH_fold ζ)⁻¹ := by
    intro ζ hζ
    obtain ⟨hl0, hl1⟩ := p2E_fold_mem_Ico L K hK ζ hζ
    refine hasSum_geometric_of_norm_lt_one ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hl0]
    calc |w| * exAH_fold ζ ≤ 1 * exAH_fold ζ := mul_le_mul_of_nonneg_right hw hl0
      _ < 1 := by linarith
  have h2 := (p2E_ms_hasSum (exAH_zeros L K) (fun ζ n ↦ (w * exAH_fold ζ) ^ n)
    (fun ζ ↦ (1 - w * exAH_fold ζ)⁻¹) h1).div_const ((L : ℝ) ^ 3)
  have hterm : ∀ n : ℕ, ((exAH_zeros L K).map fun ζ ↦ (w * exAH_fold ζ) ^ n).sum /
      (L : ℝ) ^ 3 = p2E_mom L K n * w ^ n := by
    intro n
    have h3 : ((exAH_zeros L K).map fun ζ ↦ (w * exAH_fold ζ) ^ n) =
        (exAH_zeros L K).map fun ζ ↦ w ^ n * exAH_fold ζ ^ n :=
      Multiset.map_congr rfl fun ζ _ ↦ mul_pow _ _ _
    rw [h3, Multiset.sum_map_mul_left, p2E_mom]
    ring
  simp only [hterm] at h2
  exact h2

/-- The moment series of the resolvent at a complex `|w| ≤ 1`, for `K ≥ 0`. -/
theorem p2E_resC_hasSum (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ (p2E_mom L K n : ℂ) * w ^ n) (p2E_resC L K w) := by
  have h1 : ∀ ζ ∈ exAH_zeros L K,
      HasSum (fun n : ℕ ↦ (w * (exAH_fold ζ : ℂ)) ^ n) (1 - w * (exAH_fold ζ : ℂ))⁻¹ := by
    intro ζ hζ
    obtain ⟨hl0, hl1⟩ := p2E_fold_mem_Ico L K hK ζ hζ
    refine hasSum_geometric_of_norm_lt_one ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
    calc ‖w‖ * exAH_fold ζ ≤ 1 * exAH_fold ζ := mul_le_mul_of_nonneg_right hw hl0
      _ < 1 := by linarith
  have h2 := (p2E_ms_hasSum (exAH_zeros L K) (fun ζ n ↦ (w * (exAH_fold ζ : ℂ)) ^ n)
    (fun ζ ↦ (1 - w * (exAH_fold ζ : ℂ))⁻¹) h1).div_const ((L : ℂ) ^ 3)
  have hterm : ∀ n : ℕ, ((exAH_zeros L K).map fun ζ ↦ (w * (exAH_fold ζ : ℂ)) ^ n).sum /
      (L : ℂ) ^ 3 = (p2E_mom L K n : ℂ) * w ^ n := by
    intro n
    have h3 : ((exAH_zeros L K).map fun ζ ↦ (w * (exAH_fold ζ : ℂ)) ^ n) =
        (exAH_zeros L K).map fun ζ ↦ w ^ n * (exAH_fold ζ : ℂ) ^ n :=
      Multiset.map_congr rfl fun ζ _ ↦ mul_pow _ _ _
    rw [h3, Multiset.sum_map_mul_left, p2E_mom_ofReal]
    ring
  simp only [hterm] at h2
  exact h2

/-- **(eq:trace-limit), first line, real `w`.** For `K > 0` (`0 < y < 1`), every `L` and
`|w| ≤ 1`: `𝒯_V(ξ₀ w, y) = 1 + Σ_{n ≥ 1} m_{V,n}(y) w^n`; the Taylor coefficient of `w^j` is
`m_{V,j}(y)` (`05`, lines 265-268). -/
theorem p2E_trace_series (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (w : ℝ) (hw : |w| ≤ 1) :
    HasSum (fun n : ℕ ↦ p2E_mom L K (n + 1) * w ^ (n + 1))
      (p2E_trace L K (exAE_d K * w) - 1) := by
  have h := (hasSum_nat_add_iff' 1).2 (p2E_res_hasSum L K hK.le w hw)
  rw [Finset.sum_range_one, pow_zero, mul_one, p2E_mom_zero,
    ← p2E_trace_eq_res L K hK.ne' w] at h
  exact h

/-- **(eq:trace-limit), first line** (`06`, lines 342-350). For `K ≥ 0`, every `L` and complex
`|w| < 1`, the rational function `w ↦ V⁻¹ Σ_j (1 - w λ_j)⁻¹` (which is `𝒯_V(ξ₀ w, y)` for
`0 < y < 1`, `p2E_trace_eq_res`) has no pole and equals `1 + Σ_{n ≥ 1} m_{V,n}(y) w^n`. -/
theorem p2E_trace_limit_one (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (w : ℂ) (hw : ‖w‖ < 1) :
    (∀ ζ ∈ exAH_zeros L K, 1 - w * (exAH_fold ζ : ℂ) ≠ 0) ∧
      HasSum (fun n : ℕ ↦ (p2E_mom L K (n + 1) : ℂ) * w ^ (n + 1)) (p2E_resC L K w - 1) := by
  refine ⟨p2E_no_pole L K hK w hw.le, ?_⟩
  have h := (hasSum_nat_add_iff' 1).2 (p2E_resC_hasSum L K hK w hw.le)
  rw [Finset.sum_range_one, pow_zero, mul_one, p2E_mom_zero, Complex.ofReal_one] at h
  exact h

/-! ### The magnetization -/

/-- `d/dh log(1 - λ sech² h) = 2 tanh h · λ sech² h/(1 - λ sech² h)`. -/
theorem p2E_hasDerivAt_log_factor (l h : ℝ) (hpos : 0 < 1 - l / Real.cosh h ^ 2) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 - l / Real.cosh x ^ 2))
      (2 * Real.tanh h * (l / Real.cosh h ^ 2) / (1 - l / Real.cosh h ^ 2)) h := by
  have hc : Real.cosh h ≠ 0 := (Real.cosh_pos h).ne'
  have h1 := (hasDerivAt_const h l).fun_div ((Real.hasDerivAt_cosh h).fun_pow 2)
    (pow_ne_zero 2 hc)
  have h2 := ((hasDerivAt_const h (1 : ℝ)).fun_sub h1).log hpos.ne'
  refine h2.congr_deriv ?_
  congr 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  ring

/-- `Σ_a (1 - x_a)⁻¹ = |s| + Σ_a x_a/(1 - x_a)` when no denominator vanishes. -/
theorem p2E_ms_inv_eq {α : Type*} (s : Multiset α) (x : α → ℝ) (hx : ∀ a ∈ s, 1 - x a ≠ 0) :
    (s.map fun a ↦ (1 - x a)⁻¹).sum =
      (Multiset.card s : ℝ) + (s.map fun a ↦ x a / (1 - x a)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hx a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.card_cons, ih fun b hb ↦ hx b (Multiset.mem_cons_of_mem hb)]
    push_cast
    field_simp
    ring

/-- For every `w ∈ (0, 1]` there is a field `h ≥ 0` with `sech² h = w`. -/
theorem p2E_exists_field (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    ∃ h : ℝ, 0 ≤ h ∧ 1 / Real.cosh h ^ 2 = w := by
  have hx : 0 ≤ 1 / w - 1 := by
    rw [sub_nonneg, le_div_iff₀ hw0]
    linarith
  refine ⟨Real.arsinh (Real.sqrt (1 / w - 1)),
    Real.arsinh_nonneg_iff.2 (Real.sqrt_nonneg _), ?_⟩
  rw [Real.cosh_sq', Real.sinh_arsinh, Real.sq_sqrt hx, add_sub_cancel, one_div_one_div]

/-- `tanh h = √(1 - sech² h)` for `h ≥ 0`. -/
theorem p2E_tanh_eq_sqrt (h : ℝ) (hh : 0 ≤ h) :
    Real.tanh h = Real.sqrt (1 - 1 / Real.cosh h ^ 2) := by
  have hc : Real.cosh h ≠ 0 := (Real.cosh_pos h).ne'
  have h0 : 0 ≤ Real.tanh h := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 hh) (Real.cosh_pos h).le
  have h1 : Real.tanh h ^ 2 = 1 - 1 / Real.cosh h ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, Real.sinh_sq]
    field_simp
  rw [← h1, Real.sqrt_sq h0]

/-- The resolvent at `w = sech² h` is `1 + V⁻¹ Σ_j w λ_j/(1 - w λ_j)`. -/
theorem p2E_res_eq_one_add (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    p2E_res L K (1 / Real.cosh h ^ 2) = 1 + ((exAH_zeros L K).map fun ζ ↦
      exAH_fold ζ / Real.cosh h ^ 2 / (1 - exAH_fold ζ / Real.cosh h ^ 2)).sum /
        (L : ℝ) ^ 3 := by
  have hL0 : (L : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have h1 : ((exAH_zeros L K).map fun ζ ↦ (1 - 1 / Real.cosh h ^ 2 * exAH_fold ζ)⁻¹) =
      (exAH_zeros L K).map fun ζ ↦ (1 - exAH_fold ζ / Real.cosh h ^ 2)⁻¹ :=
    Multiset.map_congr rfl fun ζ _ ↦ by rw [one_div, inv_mul_eq_div]
  rw [p2E_res, h1, p2E_ms_inv_eq (exAH_zeros L K) (fun ζ ↦ exAH_fold ζ / Real.cosh h ^ 2)
    fun ζ hζ ↦ (p2E_factor_pos L K hK h ζ hζ).ne', exAH_zeros_card, add_div]
  push_cast
  rw [div_self hL0]

/-- **The magnetization through the folded zeros.** For `K ≥ 0`, every `L` and every real `h`,
`∂_h ψ_V(y, h) = tanh h · V⁻¹ Σ_j (1 - w λ_j)⁻¹`, `w = sech² h`. -/
theorem p2E_hasDerivAt_psi_res (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ p2E_psi L K h')
      (Real.tanh h * p2E_res L K (1 / Real.cosh h ^ 2)) h := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hfun : (fun h' : ℝ ↦ p2E_psi L K h') = fun h' ↦ Real.log (2 * Real.cosh h') + 3 * K +
      ((exAH_zeros L K).map fun ζ ↦ Real.log (1 - exAH_fold ζ / Real.cosh h' ^ 2)).sum /
        (2 * (L : ℝ) ^ 3) := by
    funext h'
    have h1 := p2E_zero_log L K hK h'
    have h2 := p2E_three_K K
    linarith
  rw [hfun]
  have hc : Real.cosh h ≠ 0 := (Real.cosh_pos h).ne'
  have h1 : HasDerivAt (fun h' : ℝ ↦ Real.log (2 * Real.cosh h')) (Real.tanh h) h := by
    have h0 := ((Real.hasDerivAt_cosh h).const_mul 2).log (by positivity)
    refine h0.congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  have h2 := p2E_ms_hasDerivAt (exAH_zeros L K)
    (fun ζ (x : ℝ) ↦ Real.log (1 - exAH_fold ζ / Real.cosh x ^ 2))
    (fun ζ ↦ 2 * Real.tanh h * (exAH_fold ζ / Real.cosh h ^ 2) /
      (1 - exAH_fold ζ / Real.cosh h ^ 2)) h
    (fun ζ hζ ↦ p2E_hasDerivAt_log_factor _ h (p2E_factor_pos L K hK h ζ hζ))
  have h3 := (h1.add_const (3 * K)).fun_add (h2.div_const (2 * (L : ℝ) ^ 3))
  refine h3.congr_deriv ?_
  have h4 : ((exAH_zeros L K).map fun ζ ↦ 2 * Real.tanh h * (exAH_fold ζ / Real.cosh h ^ 2) /
      (1 - exAH_fold ζ / Real.cosh h ^ 2)) =
      (exAH_zeros L K).map fun ζ ↦ 2 * Real.tanh h *
        (exAH_fold ζ / Real.cosh h ^ 2 / (1 - exAH_fold ζ / Real.cosh h ^ 2)) :=
    Multiset.map_congr rfl fun ζ _ ↦ mul_div_assoc _ _ _
  rw [h4, Multiset.sum_map_mul_left, p2E_res_eq_one_add L K hK h]
  field_simp

/-- The magnetization per spin is `tanh h` times the resolvent of the folded zeros, for
`K ≥ 0`, every `L` and every real `h`. -/
theorem p2E_mag_eq_res (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    p2E_mag L K h = Real.tanh h * p2E_res L K (1 / Real.cosh h ^ 2) := by
  exact (p2E_hasDerivAt_psi L K h).unique (p2E_hasDerivAt_psi_res L K hK h)

/-- **(eq:magfinite), every real field.** For `K ≥ 0` (`0 < y ≤ 1`), every `L` and every real
`h` (`h = 0` included), the series `Σ_{j ≥ 1} m_{V,j}(y) w^j`, `w = sech² h`, converges and
`∂_h ψ_V(y, h) = tanh h (1 + Σ_{j ≥ 1} m_{V,j}(y) w^j)`. -/
theorem p2E_magfinite (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (h : ℝ) :
    Summable (fun j : ℕ ↦ p2E_mom L K (j + 1) * (1 / Real.cosh h ^ 2) ^ (j + 1)) ∧
      HasDerivAt (fun h' : ℝ ↦ p2E_psi L K h')
        (Real.tanh h *
          (1 + ∑' j : ℕ, p2E_mom L K (j + 1) * (1 / Real.cosh h ^ 2) ^ (j + 1))) h := by
  have hw : |1 / Real.cosh h ^ 2| ≤ 1 := by
    rw [abs_of_pos (p2E_sech_sq_mem h).1]
    exact (p2E_sech_sq_mem h).2
  have hs := (hasSum_nat_add_iff' 1).2 (p2E_res_hasSum L K hK _ hw)
  rw [Finset.sum_range_one, pow_zero, mul_one, p2E_mom_zero] at hs
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, add_sub_cancel]
  exact p2E_hasDerivAt_psi_res L K hK h

/-- **(eq:moment-resolvent), the bound in the variable `w`.** For `K ≥ 0`, every `L` and
`0 ≤ w < 1`: `∫ dν_{V,y}(λ)/(1 - wλ) = V⁻¹ Σ_j (1 - w λ_j)⁻¹ ≤ 1/√(1 - w)`. -/
theorem p2E_res_le (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (w : ℝ) (hw0 : 0 ≤ w)
    (hw1 : w < 1) : p2E_res L K w ≤ 1 / Real.sqrt (1 - w) := by
  rcases hw0.eq_or_lt with h0 | h0
  · have hL0 : (L : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
    have h1 : p2E_res L K 0 = 1 := by
      rw [p2E_res]
      simp only [zero_mul, sub_zero, inv_one]
      rw [Multiset.map_const', Multiset.sum_replicate, exAH_zeros_card, nsmul_eq_mul, mul_one]
      push_cast
      exact div_self hL0
    rw [← h0, h1, sub_zero, Real.sqrt_one, div_one]
  · obtain ⟨h, hh, hcosh⟩ := p2E_exists_field w h0 hw1.le
    have hmag := p2E_mag_eq_res L K hK h
    have hle := p2E_mag_le_one L K h
    have htanh := p2E_tanh_eq_sqrt h hh
    rw [hcosh] at hmag htanh
    have hpos : 0 < Real.sqrt (1 - w) := Real.sqrt_pos.2 (by linarith)
    rw [le_div_iff₀ hpos, mul_comm, ← htanh, ← hmag]
    exact hle

/-- **(eq:moment-resolvent).** For `K ≥ 0`, every `L` and `h > 0`, with `w = sech² h`:
`∫_{[0,1]} dν_{V,y}(λ)/(1 - wλ) = ∂_h ψ_V(y, h)/tanh h ≤ 1/√(1 - w)`, and
`tanh h = √(1 - w)`. -/
theorem p2E_moment_resolvent (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    ∫ t, (1 - 1 / Real.cosh h ^ 2 * t)⁻¹ ∂(exAH_nuL L K) =
        deriv (fun h' : ℝ ↦ p2E_psi L K h') h / Real.tanh h ∧
      deriv (fun h' : ℝ ↦ p2E_psi L K h') h / Real.tanh h ≤
        1 / Real.sqrt (1 - 1 / Real.cosh h ^ 2) ∧
      Real.tanh h = Real.sqrt (1 - 1 / Real.cosh h ^ 2) := by
  have htpos : 0 < Real.tanh h := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 hh) (Real.cosh_pos h)
  have hd : deriv (fun h' : ℝ ↦ p2E_psi L K h') h / Real.tanh h =
      p2E_res L K (1 / Real.cosh h ^ 2) := by
    rw [p2E_deriv_psi, p2E_mag_eq_res L K hK h, mul_div_cancel_left₀ _ htpos.ne']
  have hw1 : 1 / Real.cosh h ^ 2 < 1 := by
    have hc : 1 < Real.cosh h := Real.one_lt_cosh.2 hh.ne'
    have hc2 : 1 < Real.cosh h ^ 2 := by nlinarith
    rw [div_lt_one (by positivity)]
    exact hc2
  refine ⟨?_, ?_, p2E_tanh_eq_sqrt h hh.le⟩
  · rw [hd, p2E_res_eq_integral]
  · rw [hd]
    exact p2E_res_le L K hK _ (p2E_sech_sq_mem h).1.le hw1

/-! ### The invariant form of the magnetization -/

/-- `∂_h ξ = -2 u ξ` for `ξ = ξ₀ sech² h`, `u = tanh h` (`05`, line 251). -/
theorem p2E_hasDerivAt_xi (K h : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ exAE_d K / Real.cosh h' ^ 2)
      (-2 * Real.tanh h * (exAE_d K / Real.cosh h ^ 2)) h := by
  have hc : Real.cosh h ≠ 0 := (Real.cosh_pos h).ne'
  have h1 := (hasDerivAt_const h (exAE_d K)).fun_div ((Real.hasDerivAt_cosh h).fun_pow 2)
    (pow_ne_zero 2 hc)
  refine h1.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  ring

/-- `∂_h u = w` for `u = tanh h`, `w = sech² h` (`06`, line 35). -/
theorem p2E_hasDerivAt_tanh (h : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh h ^ 2) h := by
  have hc : Real.cosh h ≠ 0 := (Real.cosh_pos h).ne'
  have hfun : Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x :=
    funext fun x ↦ Real.tanh_eq_sinh_div_cosh x
  rw [hfun]
  have h1 := (Real.hasDerivAt_sinh h).fun_div (Real.hasDerivAt_cosh h) hc
  refine h1.congr_deriv ?_
  have h2 := Real.cosh_sq h
  field_simp
  linarith

/-- The chain rule for real functions, with the inner value named separately. -/
theorem p2E_hasDerivAt_comp (f g : ℝ → ℝ) (f' g' a x : ℝ) (hf : HasDerivAt f f' a)
    (hg : HasDerivAt g g' x) (ha : g x = a) : HasDerivAt (fun x ↦ f (g x)) (f' * g') x := by
  subst ha
  exact hf.comp x hg

/-- `d/dx P(x/c) = P'(x/c)/c` for a real polynomial `P`. -/
theorem p2E_hasDerivAt_eval_div (P : ℝ[X]) (c x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ P.eval (x / c)) ((derivative P).eval (x / c) / c) x := by
  have h1 := p2E_hasDerivAt_comp (fun x ↦ P.eval x) (fun x ↦ x / c) _ _ (x / c) x
    (P.hasDerivAt (x / c)) ((hasDerivAt_id' x).div_const c) rfl
  refine h1.congr_deriv ?_
  ring

/-- `R_V` is differentiable in `ξ`, with derivative `W_V'(y, ξ/(1 - y))/(1 - y)`. -/
theorem p2E_hasDerivAt_RV (L : ℕ) [NeZero L] (K ξ : ℝ) :
    HasDerivAt (p2E_RV L K)
      ((derivative (p2E_WF L (exAE_y K))).eval (ξ / (1 - exAE_y K)) / (1 - exAE_y K)) ξ := by
  exact p2E_hasDerivAt_eval_div (p2E_WF L (exAE_y K)) (1 - exAE_y K) ξ

/-- The `ξ`-derivative of `R_V`: `∂_ξ R_V = W_V'(y, ξ/(1 - y))/(1 - y)`, a polynomial in
`ξ`. -/
theorem p2E_deriv_RV (L : ℕ) [NeZero L] (K ξ : ℝ) :
    deriv (p2E_RV L K) ξ =
      (derivative (p2E_WF L (exAE_y K))).eval (ξ / (1 - exAE_y K)) / (1 - exAE_y K) := by
  exact (p2E_hasDerivAt_RV L K ξ).deriv

/-- **`R_V² = Π_j (1 - ξ α_j)`**, the norm identity (eq:fold) at `y = e^{-4K}`, `K > 0`, for
every real `ξ` and every `L`. -/
theorem p2E_RV_sq (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (ξ : ℝ) :
    p2E_RV L K ξ ^ 2 = ((exAH_zeros L K).map fun ζ ↦ 1 - ξ * p2E_alpha K ζ).prod := by
  have h := congrArg (fun P : ℝ[X] ↦ P.eval (ξ / (1 - exAE_y K))) (p2E_W_sq L K hK.le)
  simp only [eval_pow, eval_multiset_prod, Multiset.map_map] at h
  rw [p2E_RV, h]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun ζ _ ↦ ?_)
  simp only [Function.comp_apply, eval_sub, eval_one, eval_mul, eval_C, eval_X, p2E_alpha]
  ring

/-- `W_V(y, w/4) > 0` for `0 ≤ w ≤ 1` and every real `K`: at `w = sech² h` it is
`Q_V(t, y)/(1 + t)^V`, `t = e^{-2h}`. -/
theorem p2E_W_eval_pos (L : ℕ) [NeZero L] (K w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 < (p2E_WF L (exAE_y K)).eval (w / 4) := by
  rcases hw0.eq_or_lt with h0 | h0
  · rw [← h0, zero_div, ← coeff_zero_eq_eval_zero, p2E_WF, coeff_map, (exAH_W_spec L).2.1]
    simp
  · obtain ⟨h, -, hh⟩ := p2E_exists_field w h0 hw1
    have ht1 : (0 : ℝ) < 1 + Real.exp (-2 * h) := by positivity
    have hf := exAH_fold_factor h 1
    rw [hh] at hf
    have hs : Real.exp (-2 * h) / (1 + Real.exp (-2 * h)) ^ 2 = w / 4 := by
      rw [div_eq_div_iff (pow_pos ht1 2).ne' (by norm_num)]
      linarith
    have hQ := p2E_QF_eq_W L (exAE_y K) (Real.exp (-2 * h)) ht1.ne'
    rw [p2E_QF_real, hs] at hQ
    have hQpos := p2E_QR_eval_pos L K (Real.exp (-2 * h)) (Real.exp_pos _)
    rw [hQ] at hQpos
    exact (mul_pos_iff_of_pos_left (pow_pos ht1 _)).1 hQpos

/-- `R_V > 0` on `0 ≤ ξ ≤ ξ₀` (`0 ≤ w ≤ 1`), for `K > 0`: the determinant `R_V² > 0` can be
taken as the denominator of the trace (`05`, lines 269-270). -/
theorem p2E_RV_pos (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (w : ℝ) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) : 0 < p2E_RV L K (exAE_d K * w) := by
  have hy : 1 - exAE_y K ≠ 0 := by
    have h1 : exAE_y K < 1 := by
      rw [exAE_y]
      exact Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have h2 : exAE_d K * w / (1 - exAE_y K) = w / 4 := by
    rw [exAE_d]
    field_simp
  rw [p2E_RV, h2]
  exact p2E_W_eval_pos L K w hw0 hw1

/-- The derivative of a product `Π_a (1 - x c_a)` over a multiset, where no factor vanishes:
`Π_a (1 - x c_a) · Σ_a (-c_a)/(1 - x c_a)`. -/
theorem p2E_ms_hasDerivAt_prod {α : Type*} (s : Multiset α) (c : α → ℝ) (x : ℝ)
    (hx : ∀ a ∈ s, 1 - x * c a ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (s.map fun a ↦ 1 - x * c a).prod)
      ((s.map fun a ↦ 1 - x * c a).prod * (s.map fun a ↦ -c a / (1 - x * c a)).sum) x := by
  induction s using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | cons a s ih =>
    have ha := hx a (Multiset.mem_cons_self a s)
    have ih2 := ih fun b hb ↦ hx b (Multiset.mem_cons_of_mem hb)
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x * c a) (-c a) x := by
      simpa using ((hasDerivAt_id' x).mul_const (c a)).const_sub 1
    have h2 := h1.fun_mul ih2
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    refine h2.congr_deriv ?_
    generalize (s.map fun a ↦ -c a / (1 - x * c a)).sum = S
    generalize (s.map fun a ↦ 1 - x * c a).prod = P
    have h3 : (1 - x * c a) * (-c a / (1 - x * c a)) = -c a := mul_div_cancel₀ _ ha
    linear_combination (-P) * h3

/-- Where `R_V(ξ) ≠ 0` no factor `1 - ξ α_j` vanishes (`K > 0`). -/
theorem p2E_factor_ne_zero (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (ξ : ℝ)
    (hR : p2E_RV L K ξ ≠ 0) : ∀ ζ ∈ exAH_zeros L K, 1 - ξ * p2E_alpha K ζ ≠ 0 := by
  intro ζ hζ h0
  have h := p2E_RV_sq L K hK ξ
  rw [Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨ζ, hζ, h0⟩)] at h
  exact hR ((pow_eq_zero_iff two_ne_zero).1 h)

/-- The logarithmic derivative of `R_V` through the zeros:
`∂_ξ R_V/R_V = -½ Σ_j α_j/(1 - ξ α_j)` where `R_V(ξ) ≠ 0` (`K > 0`). -/
theorem p2E_logDeriv_RV (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (ξ : ℝ)
    (hR : p2E_RV L K ξ ≠ 0) :
    deriv (p2E_RV L K) ξ / p2E_RV L K ξ =
      -((exAH_zeros L K).map fun ζ ↦ p2E_alpha K ζ / (1 - ξ * p2E_alpha K ζ)).sum / 2 := by
  have hne := p2E_factor_ne_zero L K hK ξ hR
  have h1 := (p2E_hasDerivAt_RV L K ξ).fun_pow 2
  have hfun : (fun x : ℝ ↦ p2E_RV L K x ^ 2) = fun x ↦
      ((exAH_zeros L K).map fun ζ ↦ 1 - x * p2E_alpha K ζ).prod :=
    funext fun x ↦ p2E_RV_sq L K hK x
  rw [hfun] at h1
  have h2 := h1.unique (p2E_ms_hasDerivAt_prod (exAH_zeros L K) (p2E_alpha K) ξ hne)
  have h3 : ((exAH_zeros L K).map fun ζ ↦ -p2E_alpha K ζ / (1 - ξ * p2E_alpha K ζ)) =
      (exAH_zeros L K).map fun ζ ↦ (-1 : ℝ) * (p2E_alpha K ζ / (1 - ξ * p2E_alpha K ζ)) :=
    Multiset.map_congr rfl fun ζ _ ↦ by ring
  rw [← p2E_RV_sq L K hK ξ, h3, Multiset.sum_map_mul_left] at h2
  rw [(p2E_hasDerivAt_RV L K ξ).deriv]
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at h2
  generalize ((exAH_zeros L K).map fun ζ ↦ p2E_alpha K ζ / (1 - ξ * p2E_alpha K ζ)).sum = A
    at h2 ⊢
  generalize (derivative (p2E_WF L (exAE_y K))).eval (ξ / (1 - exAE_y K)) / (1 - exAE_y K) = D
    at h2 ⊢
  generalize p2E_RV L K ξ = R at h2 hR ⊢
  have h5 : R * (2 * D + R * A) = 0 := by linear_combination h2
  have h4 : 2 * D + R * A = 0 := (mul_eq_zero.1 h5).resolve_left hR
  rw [div_eq_div_iff hR two_ne_zero]
  linear_combination h4

/-- **The trace is the logarithmic derivative of `R_V`** (second and third members of
(eq:invariant-magnetization)), for `K > 0`, every `L` and every real `ξ` with `R_V(ξ) ≠ 0`:
`1 - (2ξ/V) ∂_ξ R_V/R_V = 1 + 2 ℬ_V(ξ, y) = V⁻¹ Tr((1 - ξα)⁻¹)`. Since `R_V` is a polynomial in
`ξ` over `ℚ(y)`, the trace is a rational function of `ξ`. -/
theorem p2E_trace_eq_logDeriv (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (ξ : ℝ)
    (hR : p2E_RV L K ξ ≠ 0) :
    1 - 2 * ξ / (L : ℝ) ^ 3 * (deriv (p2E_RV L K) ξ / p2E_RV L K ξ) =
        1 + 2 * p2E_calB L K ξ ∧
      1 + 2 * p2E_calB L K ξ = p2E_trace L K ξ := by
  have hne := p2E_factor_ne_zero L K hK ξ hR
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hξ : ((exAH_zeros L K).map fun ζ ↦
      ξ * p2E_alpha K ζ / (1 - ξ * p2E_alpha K ζ)) =
      (exAH_zeros L K).map fun ζ ↦ ξ * (p2E_alpha K ζ / (1 - ξ * p2E_alpha K ζ)) :=
    Multiset.map_congr rfl fun ζ _ ↦ mul_div_assoc _ _ _
  constructor
  · rw [p2E_logDeriv_RV L K hK ξ hR, p2E_calB, hξ, Multiset.sum_map_mul_left]
    generalize ((exAH_zeros L K).map fun ζ ↦ p2E_alpha K ζ / (1 - ξ * p2E_alpha K ζ)).sum = A
    field_simp
    ring
  · rw [p2E_calB, p2E_trace,
      p2E_ms_inv_eq (exAH_zeros L K) (fun ζ ↦ ξ * p2E_alpha K ζ) hne, exAH_zeros_card]
    push_cast
    field_simp

/-- **(eq:invariant-magnetization).** For `K > 0` (`0 < y < 1`), every `L` and `h ≠ 0`, with
`u = tanh h` and `ξ = ξ₀ sech² h`:
`∂_h ψ_V/u = 1 - (2ξ/V) ∂_ξ R_V/R_V = 1 + 2 ℬ_V(ξ, y) = V⁻¹ Tr((1 - ξα)⁻¹)`. -/
theorem p2E_invariant_magnetization (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (h : ℝ)
    (hh : h ≠ 0) :
    deriv (fun h' : ℝ ↦ p2E_psi L K h') h / Real.tanh h =
        1 - 2 * (exAE_d K / Real.cosh h ^ 2) / (L : ℝ) ^ 3 *
          (deriv (p2E_RV L K) (exAE_d K / Real.cosh h ^ 2) /
            p2E_RV L K (exAE_d K / Real.cosh h ^ 2)) ∧
      1 - 2 * (exAE_d K / Real.cosh h ^ 2) / (L : ℝ) ^ 3 *
          (deriv (p2E_RV L K) (exAE_d K / Real.cosh h ^ 2) /
            p2E_RV L K (exAE_d K / Real.cosh h ^ 2)) =
        1 + 2 * p2E_calB L K (exAE_d K / Real.cosh h ^ 2) ∧
      1 + 2 * p2E_calB L K (exAE_d K / Real.cosh h ^ 2) =
        p2E_trace L K (exAE_d K / Real.cosh h ^ 2) := by
  have hξ : exAE_d K / Real.cosh h ^ 2 = exAE_d K * (1 / Real.cosh h ^ 2) := by ring
  have hR : p2E_RV L K (exAE_d K / Real.cosh h ^ 2) ≠ 0 := by
    rw [hξ]
    exact (p2E_RV_pos L K hK _ (p2E_sech_sq_mem h).1.le (p2E_sech_sq_mem h).2).ne'
  obtain ⟨h1, h2⟩ := p2E_trace_eq_logDeriv L K hK _ hR
  refine ⟨?_, h1, h2⟩
  have ht : Real.tanh h ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (Real.sinh_ne_zero.2 hh) (Real.cosh_pos h).ne'
  rw [h1, h2, p2E_deriv_psi, p2E_mag_eq_res L K hK.le h, mul_div_cancel_left₀ _ ht, hξ,
    p2E_trace_eq_res L K hK.ne']

/-- The derivative of one term of the reciprocal basis: with `N = n + 2j` and
`s = t/(1 + t)²`, the operator `(1 + t) d/dt - N` sends `t^j (1 + t)^n` to
`j t^{j-1} (1 - t) (1 + t)^n`. -/
theorem p2E_recip_term_deriv {F : Type*} [Field F] (t w : F) (n j : ℕ) :
    (derivative (C w * X ^ j * (1 + X) ^ n : F[X])).eval t * (1 + t) -
        ((n + 2 * j : ℕ) : F) * (w * t ^ j * (1 + t) ^ n) =
      (1 - t) * (1 + t) ^ n * (w * (j : F) * t ^ (j - 1)) := by
  have h1 : (derivative ((1 + X : F[X]) ^ n)).eval t * (1 + t) = (n : F) * (1 + t) ^ n := by
    rw [derivative_pow]
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X, derivative_add,
      derivative_one, derivative_X, zero_add, mul_one]
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      ring
  rw [derivative_mul, derivative_C_mul, derivative_X_pow]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one]
  have h2 : w * ((j : F) * t ^ (j - 1)) * (1 + t) ^ n * (1 + t) +
      w * t ^ j * ((derivative ((1 + X : F[X]) ^ n)).eval t * (1 + t)) -
        ((n + 2 * j : ℕ) : F) * (w * t ^ j * (1 + t) ^ n) =
      (1 - t) * (1 + t) ^ n * (w * (j : F) * t ^ (j - 1)) := by
    rw [h1]
    rcases j with _ | j
    · push_cast
      ring
    · rw [Nat.add_sub_cancel, pow_succ t j]
      push_cast
      ring
  rw [← h2]
  ring

/-- **The derivative of `Q_V` through `W_V`** at the points of a field: with `s = t/(1 + t)²`,
`((1 + t) Q_V'(t) - V Q_V(t)) (1 + t)² = (1 - t) (1 + t)^V W_V'(y, s)`, i.e.
`(1 + t)³ ∂_t R_V = (1 - t) ∂_s W_V`. -/
theorem p2E_QF_deriv_eq_W {F : Type*} [Field F] (L : ℕ) [NeZero L] (y t : F)
    (ht1 : 1 + t ≠ 0) :
    ((derivative (p2E_QF L y)).eval t * (1 + t) - (L ^ 3 : ℕ) * (p2E_QF L y).eval t) *
        (1 + t) ^ 2 =
      (1 - t) * (1 + t) ^ (L ^ 3) * (derivative (p2E_WF L y)).eval (t / (1 + t) ^ 2) := by
  have hdeg : (p2E_WF L y).natDegree ≤ L ^ 3 / 2 := natDegree_map_le.trans (exAH_W_spec L).1
  have hQ : p2E_QF L y = ∑ j ∈ Finset.range (L ^ 3 / 2 + 1),
      C ((p2E_WF L y).coeff j) * X ^ j * (1 + X) ^ (L ^ 3 - 2 * j) := by
    rw [p2E_QF]
    conv_lhs => rw [(exAH_W_spec L).2.2]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
      map_X, map_C, p2E_WF, coeff_map]
  have hW : (derivative (p2E_WF L y)).eval (t / (1 + t) ^ 2) =
      ∑ j ∈ Finset.range (L ^ 3 / 2 + 1),
        (p2E_WF L y).coeff j * (j : F) * (t / (1 + t) ^ 2) ^ (j - 1) := by
    rw [derivative_eval, sum_over_range' _ (fun n ↦ by simp) (L ^ 3 / 2 + 1)
      (lt_of_le_of_lt hdeg (Nat.lt_succ_self _))]
  rw [hW]
  conv_lhs => rw [hQ]
  rw [derivative_sum, eval_finsetSum, eval_finsetSum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2 : L ^ 3 - 2 * j + 2 * j = L ^ 3 := by
    have := Finset.mem_range.1 hj
    omega
  have h := p2E_recip_term_deriv t ((p2E_WF L y).coeff j) (L ^ 3 - 2 * j) j
  rw [hj2] at h
  have hev : (C ((p2E_WF L y).coeff j) * X ^ j * (1 + X) ^ (L ^ 3 - 2 * j) : F[X]).eval t =
      (p2E_WF L y).coeff j * t ^ j * (1 + t) ^ (L ^ 3 - 2 * j) := by
    simp
  rw [hev, h]
  rcases j with _ | j
  · simp
  · have h3 : (1 + t) ^ (L ^ 3) =
        (1 + t) ^ (L ^ 3 - 2 * (j + 1)) * (((1 + t) ^ 2) ^ j * (1 + t) ^ 2) := by
      rw [← pow_succ, ← pow_mul, ← pow_add, hj2]
    rw [h3, Nat.add_sub_cancel, div_pow]
    have h4 : (1 + t) ^ 2 ≠ 0 := pow_ne_zero 2 ht1
    field_simp

/-- **The logarithmic derivative of `R_V` lies in `E(ξ)`** (`05`, lines 260-261), at the
points `y`, `t` of any field `F` (the paper's statement is the case `F = E(t)`, `E = ℚ(y)`,
with `y`, `t` the generators): with `∂_ξ = (1 + t)³/((1 - y)(1 - t)) ∂_t` of
(eq:magnetic-derivation) and `∂_t R_V = (Q_V'(1 + t) - V Q_V)/(1 + t)^{V+1}`, the quotient
`∂_ξ R_V/R_V` is the value at `ξ = (1 - y) t/(1 + t)²` of the rational function
`W_V'(y, ξ/(1 - y))/((1 - y) W_V(y, ξ/(1 - y)))` of `ξ` over `ℚ(y)`. (The membership in the
field `E(ξ)` itself is `p2E_logDeriv_RV_mem`, file `P2EFixed.lean`.) -/
theorem p2E_logDeriv_RV_fixed {F : Type*} [Field F] (L : ℕ) [NeZero L] (y t : F)
    (ht1 : 1 + t ≠ 0) (ht2 : 1 - t ≠ 0) (hy : 1 - y ≠ 0) (hQ : (p2E_QF L y).eval t ≠ 0) :
    (1 + t) ^ 3 / ((1 - y) * (1 - t)) *
        (((derivative (p2E_QF L y)).eval t * (1 + t) - (L ^ 3 : ℕ) * (p2E_QF L y).eval t) /
          (1 + t) ^ (L ^ 3 + 1)) / ((p2E_QF L y).eval t / (1 + t) ^ (L ^ 3)) =
      (derivative (p2E_WF L y)).eval ((1 - y) * t / (1 + t) ^ 2 / (1 - y)) /
        ((1 - y) * (p2E_WF L y).eval ((1 - y) * t / (1 + t) ^ 2 / (1 - y))) := by
  have hs : (1 - y) * t / (1 + t) ^ 2 / (1 - y) = t / (1 + t) ^ 2 := by
    field_simp
  have hQW := p2E_QF_eq_W L y t ht1
  have hd := p2E_QF_deriv_eq_W L y t ht1
  have hW : (p2E_WF L y).eval (t / (1 + t) ^ 2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQW
    exact hQ hQW
  rw [hs]
  have hp : (1 + t) ^ (L ^ 3) ≠ 0 := pow_ne_zero _ ht1
  have hN : (derivative (p2E_QF L y)).eval t * (1 + t) - (L ^ 3 : ℕ) * (p2E_QF L y).eval t =
      (1 - t) * (1 + t) ^ (L ^ 3) * (derivative (p2E_WF L y)).eval (t / (1 + t) ^ 2) /
        (1 + t) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 ht1), hd]
  rw [hN, hQW, pow_succ (1 + t) (L ^ 3)]
  generalize (derivative (p2E_WF L y)).eval (t / (1 + t) ^ 2) = D
  generalize (p2E_WF L y).eval (t / (1 + t) ^ 2) = W at hW ⊢
  generalize (1 + t) ^ (L ^ 3) = A at hp ⊢
  field_simp

/-- **At `t = e^{-2h}` the expression of (eq:response-positive) is `∂_h ψ_V(y, h)`** (`05`,
lines 147-148), for all real `K`, `h` (the paper takes `h > 0`). -/
theorem p2E_response_real (L : ℕ) [NeZero L] (K h : ℝ) :
    1 - 2 * Real.exp (-2 * h) * (derivative (exAH_QR L K)).eval (Real.exp (-2 * h)) /
        ((L : ℝ) ^ 3 * (exAH_QR L K).eval (Real.exp (-2 * h))) =
      deriv (fun h' : ℝ ↦ p2E_psi L K h') h := by
  exact (p2E_magpos L K h).1.symm

/-! ### The field response -/

/-- **(eq:finite-field-response), first line.** For `K > 0` (`0 < y < 1`), every `L` and every
real `h` (the paper takes `h ≠ 0`): `∂_h ψ_V(y, h) = u 𝒯_V(ξ, y)`, `u = tanh h`,
`ξ = ξ₀ sech² h`. -/
theorem p2E_field_response_one (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (h : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ p2E_psi L K h')
      (Real.tanh h * p2E_trace L K (exAE_d K / Real.cosh h ^ 2)) h := by
  have h1 := p2E_hasDerivAt_psi_res L K hK.le h
  rw [← p2E_trace_eq_res L K hK.ne', mul_one_div] at h1
  exact h1

/-- The `ξ`-derivative of the trace: `∂_ξ 𝒯_V(ξ, y) = V⁻¹ Σ_j α_j/(1 - ξ α_j)²` wherever no
denominator vanishes. -/
theorem p2E_hasDerivAt_trace (L : ℕ) [NeZero L] (K ξ : ℝ)
    (hξ : ∀ ζ ∈ exAH_zeros L K, 1 - ξ * p2E_alpha K ζ ≠ 0) :
    HasDerivAt (p2E_trace L K)
      (((exAH_zeros L K).map fun ζ ↦ p2E_alpha K ζ / (1 - ξ * p2E_alpha K ζ) ^ 2).sum /
        (L : ℝ) ^ 3) ξ := by
  have h1 : ∀ ζ ∈ exAH_zeros L K, HasDerivAt (fun x : ℝ ↦ (1 - x * p2E_alpha K ζ)⁻¹)
      (p2E_alpha K ζ / (1 - ξ * p2E_alpha K ζ) ^ 2) ξ := by
    intro ζ hζ
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x * p2E_alpha K ζ) (-p2E_alpha K ζ) ξ := by
      simpa using ((hasDerivAt_id' ξ).mul_const (p2E_alpha K ζ)).const_sub 1
    have h3 := h2.fun_inv (hξ ζ hζ)
    refine h3.congr_deriv ?_
    rw [neg_neg]
  exact (p2E_ms_hasDerivAt (exAH_zeros L K) (fun ζ (x : ℝ) ↦ (1 - x * p2E_alpha K ζ)⁻¹)
    (fun ζ ↦ p2E_alpha K ζ / (1 - ξ * p2E_alpha K ζ) ^ 2) ξ h1).div_const ((L : ℝ) ^ 3)

/-- **(eq:finite-field-response), second line.** For `K > 0` (`0 < y < 1`), every `L` and
every real `h` (the paper takes `h ≠ 0`):
`∂_h² ψ_V(y, h) = w 𝒯_V(ξ, y) - 2 u² ξ ∂_ξ 𝒯_V(ξ, y)`, with `u = tanh h`, `w = sech² h`,
`ξ = ξ₀ w`. The first derivative is `u` times a rational function of `ξ`, the second is a
rational function of `ξ` (`w = ξ/ξ₀`, `u² = 1 - ξ/ξ₀`, `p2E_trace_eq_logDeriv`); the
memberships in `uE(ξ)` and `E(ξ)` before specialization are `p2E_response_mem`, file
`P2EFixed.lean`. -/
theorem p2E_field_response_two (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 < K) (h : ℝ) :
    HasDerivAt (deriv fun h' : ℝ ↦ p2E_psi L K h')
      (1 / Real.cosh h ^ 2 * p2E_trace L K (exAE_d K / Real.cosh h ^ 2) -
        2 * Real.tanh h ^ 2 * (exAE_d K / Real.cosh h ^ 2) *
          deriv (p2E_trace L K) (exAE_d K / Real.cosh h ^ 2)) h := by
  have hξ : exAE_d K / Real.cosh h ^ 2 = exAE_d K * (1 / Real.cosh h ^ 2) := by ring
  have hR : p2E_RV L K (exAE_d K / Real.cosh h ^ 2) ≠ 0 := by
    rw [hξ]
    exact (p2E_RV_pos L K hK _ (p2E_sech_sq_mem h).1.le (p2E_sech_sq_mem h).2).ne'
  have hT := p2E_hasDerivAt_trace L K _ (p2E_factor_ne_zero L K hK _ hR)
  have hfun : (deriv fun h' : ℝ ↦ p2E_psi L K h') = fun h' ↦
      Real.tanh h' * p2E_trace L K (exAE_d K / Real.cosh h' ^ 2) :=
    funext fun h' ↦ (p2E_field_response_one L K hK h').deriv
  rw [hfun, hT.deriv]
  have h1 := (p2E_hasDerivAt_tanh h).fun_mul
    (p2E_hasDerivAt_comp _ (fun h' : ℝ ↦ exAE_d K / Real.cosh h' ^ 2) _ _ _ h hT
      (p2E_hasDerivAt_xi K h) rfl)
  refine h1.congr_deriv ?_
  ring

end

end Ising3D
