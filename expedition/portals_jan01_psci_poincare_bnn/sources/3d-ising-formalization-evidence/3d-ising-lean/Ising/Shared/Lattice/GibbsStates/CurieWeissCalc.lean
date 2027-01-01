import Ising.Shared.Foundations.Prelude

/-!
# Calculus for the Curie–Weiss variational problem

The function `μ ↦ log cosh μ - μ² / (2β)` is maximal at `0` for `β ≤ 1` and at the positive
solution `l` of `l / tanh l = β` for `β > 1`; `l ↦ l / tanh l` is a strictly increasing
bijection from `(0, ∞)` onto `(1, ∞)`.
-/

open Filter Topology

namespace Ising3D

/-- For `0 < β ≤ 1` the maximum of `log cosh μ - μ² / (2β)` is `0`, attained at `μ = 0`. -/
theorem log_cosh_sub_le_of_le_one (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) (μ : ℝ) :
    Real.log (Real.cosh μ) - μ ^ 2 / (2 * β) ≤
      Real.log (Real.cosh 0) - (0 : ℝ) ^ 2 / (2 * β) := by
  have h1 : Real.log (Real.cosh μ) ≤ μ ^ 2 / 2 := by
    calc Real.log (Real.cosh μ) ≤ Real.log (Real.exp (μ ^ 2 / 2)) :=
          Real.log_le_log (Real.cosh_pos μ) (Real.cosh_le_exp_half_sq μ)
      _ = μ ^ 2 / 2 := Real.log_exp _
  have h2 : μ ^ 2 / 2 ≤ μ ^ 2 / (2 * β) :=
    div_le_div_of_nonneg_left (sq_nonneg μ) (by positivity) (by linarith)
  rw [Real.cosh_zero, Real.log_one]
  norm_num
  linarith

/-- `tanh x > 0` for `x > 0`. -/
private theorem tanh_pos_aux {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

/-- `1 - tanh² x = 1 / cosh² x`. -/
private theorem one_sub_tanh_sq_eq (x : ℝ) : 1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination (Real.cosh_sq x)

/-- `tanh x - x (1 - tanh² x) = (sinh x cosh x - x) / cosh² x`. -/
private theorem tanh_sub_mul_eq (x : ℝ) :
    Real.tanh x - x * (1 - Real.tanh x ^ 2) =
      (Real.sinh x * Real.cosh x - x) / Real.cosh x ^ 2 := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [one_sub_tanh_sq_eq, Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- `x < sinh x cosh x` for `x > 0` (equivalently `2x < sinh 2x`). -/
private theorem lt_sinh_mul_cosh {x : ℝ} (hx : 0 < x) : x < Real.sinh x * Real.cosh x := by
  have h := Real.self_lt_sinh_iff.mpr (by linarith : 0 < 2 * x)
  rw [Real.sinh_two_mul] at h
  linarith

/-- The derivative of `tanh` is `1 - tanh²`. -/
private theorem hasStrictDerivAt_tanh_aux (x : ℝ) :
    HasStrictDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasStrictDerivAt_sinh x).div (Real.hasStrictDerivAt_cosh x) hc
  have hfun : Real.sinh / Real.cosh = Real.tanh := by
    funext y
    rw [Pi.div_apply]
    exact (Real.tanh_eq_sinh_div_cosh y).symm
  rw [hfun] at h
  convert h using 1
  rw [one_sub_tanh_sq_eq]
  field_simp
  linear_combination (-1 : ℝ) * Real.cosh_sq x

/-- `0 < tanh l - l (1 - tanh² l)` for `l > 0` (equivalently `2l < sinh 2l`). -/
theorem tanh_sub_mul_pos (l : ℝ) (hl : 0 < l) :
    0 < Real.tanh l - l * (1 - Real.tanh l ^ 2) := by
  rw [tanh_sub_mul_eq]
  exact div_pos (sub_pos.mpr (lt_sinh_mul_cosh hl)) (pow_pos (Real.cosh_pos l) 2)

/-- The derivative of `l ↦ l / tanh l` at `l > 0`. -/
theorem hasStrictDerivAt_div_tanh (l : ℝ) (hl : 0 < l) :
    HasStrictDerivAt (fun x : ℝ ↦ x / Real.tanh x)
      ((Real.tanh l - l * (1 - Real.tanh l ^ 2)) / Real.tanh l ^ 2) l := by
  have h := (hasStrictDerivAt_id l).div (hasStrictDerivAt_tanh_aux l) (tanh_pos_aux hl).ne'
  have hfun : (id / Real.tanh : ℝ → ℝ) = fun x : ℝ ↦ x / Real.tanh x := rfl
  rw [hfun] at h
  convert h using 1
  simp only [one_mul, id]

/-- `l ↦ l / tanh l` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_div_tanh : StrictMonoOn (fun l : ℝ ↦ l / Real.tanh l) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    exact (hasStrictDerivAt_div_tanh x hx).hasDerivAt.continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasStrictDerivAt_div_tanh x hx).hasDerivAt.deriv]
    exact div_pos (tanh_sub_mul_pos x hx) (pow_pos (tanh_pos_aux hx) 2)

/-- `1 < l / tanh l` for `l > 0`. -/
theorem one_lt_div_tanh (l : ℝ) (hl : 0 < l) : 1 < l / Real.tanh l := by
  have ht := tanh_pos_aux hl
  have h := Real.sum_range_le_artanh ht.le (Real.tanh_lt_one l) 2
  rw [Real.artanh_tanh] at h
  norm_num [Finset.sum_range_succ] at h
  rw [one_lt_div ht]
  linarith [pow_pos ht 3]

/-- `f x / x → 1` as `x → 0⁺` when `f 0 = 0` and `f' 0 = 1`. -/
private theorem tendsto_div_self_of_hasDerivAt {f : ℝ → ℝ} (hf : HasDerivAt f 1 0)
    (h0 : f 0 = 0) : Tendsto (fun x : ℝ ↦ f x / x) (𝓝[>] 0) (𝓝 1) := by
  have h := hf.tendsto_slope_zero_right
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at h
  refine h.congr fun x ↦ ?_
  rw [inv_mul_eq_div]

/-- `tanh x / x → 1` as `x → 0⁺`. -/
private theorem tendsto_tanh_div_self :
    Tendsto (fun x : ℝ ↦ Real.tanh x / x) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_div_self_of_hasDerivAt _ Real.tanh_zero
  simpa using (hasStrictDerivAt_tanh_aux 0).hasDerivAt

/-- `l / tanh l → 1` as `l → 0⁺`. -/
theorem tendsto_div_tanh_zero :
    Tendsto (fun l : ℝ ↦ l / Real.tanh l) (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_tanh_div_self.inv₀ one_ne_zero
  simp only [inv_div, inv_one] at h
  exact h

/-- For `l > 0` and `β = l / tanh l`, the maximum of `log cosh μ - μ² / (2β)` is attained at
`μ = l`. -/
theorem log_cosh_sub_le_of_tanh (l : ℝ) (hl : 0 < l) (μ : ℝ) :
    Real.log (Real.cosh μ) - μ ^ 2 / (2 * (l / Real.tanh l)) ≤
      Real.log (Real.cosh l) - l ^ 2 / (2 * (l / Real.tanh l)) := by
  have hβ : 0 < l / Real.tanh l := div_pos hl (tanh_pos_aux hl)
  generalize hβdef : l / Real.tanh l = β at hβ ⊢
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.log (Real.cosh y) - y ^ 2 / (2 * β))
      (Real.tanh x - x / β) x := by
    intro x
    have h1 := (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
    have h2 := (hasDerivAt_pow 2 x).div_const (2 * β)
    convert h1.sub h2 using 1
    have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  have hcont : Continuous (fun y : ℝ ↦ Real.log (Real.cosh y) - y ^ 2 / (2 * β)) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hdiff : Differentiable ℝ (fun y : ℝ ↦ Real.log (Real.cosh y) - y ^ 2 / (2 * β)) :=
    fun x ↦ (hd x).differentiableAt
  rw [← Real.cosh_abs μ, ← sq_abs μ]
  rcases le_total |μ| l with hμ | hμ
  · have hmono : MonotoneOn (fun y : ℝ ↦ Real.log (Real.cosh y) - y ^ 2 / (2 * β))
        (Set.Icc 0 l) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 l) hcont.continuousOn
        hdiff.differentiableOn
      intro x hx
      rw [interior_Icc] at hx
      have htx := tanh_pos_aux hx.1
      have hlt := strictMonoOn_div_tanh (Set.mem_Ioi.mpr hx.1) (Set.mem_Ioi.mpr hl) hx.2
      simp only [hβdef] at hlt
      rw [div_lt_iff₀ htx] at hlt
      rw [(hd x).deriv, sub_nonneg, div_le_iff₀ hβ]
      linarith
    exact hmono ⟨abs_nonneg μ, hμ⟩ ⟨hl.le, le_rfl⟩ hμ
  · have hanti : AntitoneOn (fun y : ℝ ↦ Real.log (Real.cosh y) - y ^ 2 / (2 * β))
        (Set.Ici l) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici l) hcont.continuousOn
        hdiff.differentiableOn
      intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := lt_trans hl hx
      have htx := tanh_pos_aux hx0
      have hlt := strictMonoOn_div_tanh (Set.mem_Ioi.mpr hl) (Set.mem_Ioi.mpr hx0) hx
      simp only [hβdef] at hlt
      rw [lt_div_iff₀ htx] at hlt
      rw [(hd x).deriv, sub_nonpos, le_div_iff₀ hβ]
      linarith
    exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hμ) hμ

/-- `sinh x / x → 1` as `x → 0⁺`. -/
private theorem tendsto_sinh_div_self :
    Tendsto (fun x : ℝ ↦ Real.sinh x / x) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_div_self_of_hasDerivAt _ Real.sinh_zero
  simpa using Real.hasDerivAt_sinh 0

/-- `(sinh x cosh x - x) / x³ → 2 / 3` as `x → 0⁺` (L'Hôpital). -/
private theorem tendsto_sinh_mul_cosh_sub_div :
    Tendsto (fun x : ℝ ↦ (Real.sinh x * Real.cosh x - x) / x ^ 3) (𝓝[>] 0) (𝓝 (2 / 3)) := by
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := fun x ↦ 2 * Real.sinh x ^ 2)
    (g' := fun x ↦ 3 * x ^ 2)
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    have h := ((Real.hasDerivAt_sinh x).mul (Real.hasDerivAt_cosh x)).sub (hasDerivAt_id' x)
    convert h using 1
    linear_combination (-1 : ℝ) * Real.cosh_sq x
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    simpa using hasDerivAt_pow 3 x
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (mul_pos (by norm_num) (pow_pos hx 2)).ne'
  · have h : Continuous (fun x : ℝ ↦ Real.sinh x * Real.cosh x - x) := by fun_prop
    have h0 := h.tendsto 0
    simp only [Real.sinh_zero, zero_mul, sub_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · have h : Continuous (fun x : ℝ ↦ x ^ 3) := by fun_prop
    have h0 := h.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · have h := (tendsto_sinh_div_self.pow 2).const_mul (2 / 3)
    rw [one_pow, mul_one] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
    have hx0 : x ≠ 0 := ne_of_gt hx
    field_simp

/-- The limit behind `ψ''(1⁺) = 3/2`. -/
theorem tendsto_tanh_cube_div :
    Tendsto (fun l : ℝ ↦ Real.tanh l ^ 3 * (1 - Real.tanh l ^ 2) /
      (Real.tanh l - l * (1 - Real.tanh l ^ 2))) (𝓝[>] 0) (𝓝 (3 / 2)) := by
  have h := (tendsto_tanh_div_self.pow 3).div tendsto_sinh_mul_cosh_sub_div (by norm_num)
  rw [one_pow, one_div_div] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hd : Real.sinh x * Real.cosh x - x ≠ 0 := (sub_pos.mpr (lt_sinh_mul_cosh hx)).ne'
  simp only [Pi.div_apply]
  rw [tanh_sub_mul_eq, one_sub_tanh_sq_eq]
  field_simp

end Ising3D
