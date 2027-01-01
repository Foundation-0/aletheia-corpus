import Ising.Shared.Foundations.Prelude

/-!
# The complex inverse hyperbolic tangent on the unit disc, and functions of exponential type
composed with it
-/

open scoped Topology

namespace Ising3D

/-- The complex inverse hyperbolic tangent `artanh z = (log (1 + z) - log (1 - z)) / 2`, analytic
on the open unit disc. -/
noncomputable def cartanh (z : ℂ) : ℂ := (Complex.log (1 + z) - Complex.log (1 - z)) / 2

/-- On the unit disc, the real part of `1 + z` is positive. -/
theorem disc_re_one_add_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 + z).re := by
  have := Complex.abs_re_le_norm z
  rw [Complex.add_re, Complex.one_re]
  linarith [neg_abs_le z.re]

/-- On the unit disc, the real part of `1 - z` is positive. -/
theorem disc_re_one_sub_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 - z).re := by
  have := Complex.abs_re_le_norm z
  rw [Complex.sub_re, Complex.one_re]
  linarith [le_abs_self z.re]

/-- On the unit disc, `1 + z ≠ 0`. -/
theorem disc_one_add_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 := by
  intro h
  have := disc_re_one_add_pos hz
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

/-- On the unit disc, `1 - z ≠ 0`. -/
theorem disc_one_sub_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  have := disc_re_one_sub_pos hz
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

/-- On the unit disc, `1 - z ^ 2 ≠ 0`. -/
theorem disc_one_sub_sq_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ^ 2 ≠ 0 := by
  have h : 1 - z ^ 2 = (1 + z) * (1 - z) := by ring
  rw [h]
  exact mul_ne_zero (disc_one_add_ne_zero hz) (disc_one_sub_ne_zero hz)

/-- `artanh 0 = 0`. -/
theorem cartanh_zero : cartanh 0 = 0 := by
  simp [cartanh]

/-- `tanh (artanh z) = z` on the unit disc. -/
theorem tanh_cartanh (z : ℂ) (hz : ‖z‖ < 1) : Complex.tanh (cartanh z) = z := by
  have h1 := disc_one_add_ne_zero hz
  have h2 := disc_one_sub_ne_zero hz
  have ha : Complex.exp (cartanh z) ^ 2 * (1 - z) = 1 + z := by
    rw [← Complex.exp_natCast_mul, cartanh]
    have : ((2 : ℕ) : ℂ) * ((Complex.log (1 + z) - Complex.log (1 - z)) / 2) =
        Complex.log (1 + z) - Complex.log (1 - z) := by
      push_cast
      ring
    rw [this, Complex.exp_sub, Complex.exp_log h1, Complex.exp_log h2]
    field_simp
  set a := Complex.exp (cartanh z) with ha_def
  have hne : a ≠ 0 := Complex.exp_ne_zero _
  have hden : a ^ 2 + 1 ≠ 0 := by
    intro h
    have : (a ^ 2 + 1) * (1 - z) = 2 := by linear_combination ha
    rw [h, zero_mul] at this
    norm_num at this
  rw [Complex.tanh_eq_sinh_div_cosh, Complex.sinh, Complex.cosh, Complex.exp_neg, ← ha_def]
  rw [div_eq_iff]
  · field_simp
    linear_combination ha
  · intro h
    apply hden
    field_simp at h
    linear_combination h

/-- The derivative of `artanh` on the unit disc is `1 / (1 - z²)`. -/
theorem hasDerivAt_cartanh (z : ℂ) (hz : ‖z‖ < 1) : HasDerivAt cartanh (1 / (1 - z ^ 2)) z := by
  have h1 := disc_one_add_ne_zero hz
  have h2 := disc_one_sub_ne_zero hz
  have d1 : HasDerivAt (fun x : ℂ ↦ Complex.log (1 + x)) (1 / (1 + z)) z := by
    have := ((hasDerivAt_id z).const_add 1).clog (Or.inl (disc_re_one_add_pos hz))
    simpa using this
  have d2 : HasDerivAt (fun x : ℂ ↦ Complex.log (1 - x)) (-1 / (1 - z)) z := by
    have := ((hasDerivAt_id z).const_sub 1).clog (Or.inl (disc_re_one_sub_pos hz))
    simpa using this
  have h3 : 1 - z ^ 2 = (1 + z) * (1 - z) := by ring
  have e : 1 / (1 - z ^ 2) = (1 / (1 + z) - -1 / (1 - z)) / 2 := by
    rw [h3]
    field_simp
    ring
  rw [e]
  exact (d1.sub d2).div_const 2

/-- For `0 < ‖w‖ ≤ 2`, `‖log w‖ ≤ π + 2 log 2 - log ‖w‖`. -/
theorem norm_log_le_of_norm_le_two {w : ℂ} (hw : w ≠ 0) (hw2 : ‖w‖ ≤ 2) :
    ‖Complex.log w‖ ≤ Real.pi + 2 * Real.log 2 - Real.log ‖w‖ := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
  rw [Complex.log_re, Complex.log_im] at h1
  have h2 := Complex.abs_arg_le_pi w
  have h3 : Real.log ‖w‖ ≤ Real.log 2 := Real.log_le_log hpos hw2
  have h4 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h5 : |Real.log ‖w‖| ≤ 2 * Real.log 2 - Real.log ‖w‖ := by
    rw [abs_le]
    constructor <;> linarith
  linarith

/-- On the unit disc, `‖artanh z‖ ≤ π + 2 log 2 - log ‖1 - z²‖ / 2`. -/
theorem norm_cartanh_le {z : ℂ} (hz : ‖z‖ < 1) :
    ‖cartanh z‖ ≤ Real.pi + 2 * Real.log 2 - Real.log ‖1 - z ^ 2‖ / 2 := by
  have h1 := disc_one_add_ne_zero hz
  have h2 := disc_one_sub_ne_zero hz
  have n1 : ‖1 + z‖ ≤ 2 := by
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have n2 : ‖1 - z‖ ≤ 2 := by
    calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hprod : ‖1 - z ^ 2‖ = ‖1 + z‖ * ‖1 - z‖ := by
    rw [← norm_mul]
    congr 1
    ring
  rw [hprod, Real.log_mul (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2)]
  have e1 := norm_log_le_of_norm_le_two h1 n1
  have e2 := norm_log_le_of_norm_le_two h2 n2
  have : ‖cartanh z‖ ≤ (‖Complex.log (1 + z)‖ + ‖Complex.log (1 - z)‖) / 2 := by
    rw [cartanh, norm_div, Complex.norm_two]
    gcongr
    exact norm_sub_le _ _
  linarith

/-- On the unit disc, if `B / 2 ≤ N` then
`‖1 - z²‖ ^ N * exp (B ‖artanh z‖) ≤ exp (N log 2 + B (π + 2 log 2))`. -/
theorem norm_pow_mul_exp_cartanh_le {z : ℂ} (hz : ‖z‖ < 1) {B : ℝ} (hB : 0 ≤ B) {N : ℕ}
    (hN : B / 2 ≤ N) :
    ‖1 - z ^ 2‖ ^ N * Real.exp (B * ‖cartanh z‖) ≤
      Real.exp (N * Real.log 2 + B * (Real.pi + 2 * Real.log 2)) := by
  have hc := norm_cartanh_le hz
  have hρpos : 0 < ‖1 - z ^ 2‖ := norm_pos_iff.mpr (disc_one_sub_sq_ne_zero hz)
  have hρ2 : ‖1 - z ^ 2‖ ≤ 2 := by
    have hz2 : ‖z‖ ^ 2 ≤ 1 := by
      have := norm_nonneg z
      nlinarith
    calc ‖1 - z ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one, norm_pow]; linarith
  rw [← Real.exp_log (pow_pos hρpos N), ← Real.exp_add, Real.exp_le_exp, Real.log_pow]
  have hl : Real.log ‖1 - z ^ 2‖ ≤ Real.log 2 := Real.log_le_log hρpos hρ2
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have k1 : B * ‖cartanh z‖ ≤ B * (Real.pi + 2 * Real.log 2 - Real.log ‖1 - z ^ 2‖ / 2) :=
    mul_le_mul_of_nonneg_left hc hB
  have k2 : ((N : ℝ) - B / 2) * Real.log ‖1 - z ^ 2‖ ≤ ((N : ℝ) - B / 2) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl (by linarith)
  have k3 : 0 ≤ B * Real.log 2 := mul_nonneg hB hl2
  nlinarith

/-- If `F` is entire and `F`, `F'` are bounded by `A exp (B ‖K‖)`, then for some `M` the function
`z ↦ (1 - z²)^M F (artanh z)` is holomorphic on the unit disc with bounded derivative. -/
theorem exists_bounded_deriv_of_exp_type (F : ℂ → ℂ) (A B : ℝ) (hF : Differentiable ℂ F)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ K : ℂ, ‖F K‖ ≤ A * Real.exp (B * ‖K‖) ∧ ‖deriv F K‖ ≤ A * Real.exp (B * ‖K‖)) :
    ∃ (M : ℕ) (C : ℝ),
      DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z ^ 2) ^ M * F (cartanh z)) (Metric.ball 0 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖deriv (fun z : ℂ ↦ (1 - z ^ 2) ^ M * F (cartanh z)) z‖ ≤ C := by
  set N : ℕ := ⌈B / 2⌉₊ with hNdef
  have hN : B / 2 ≤ N := Nat.le_ceil _
  have hder : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun z : ℂ ↦ (1 - z ^ 2) ^ (N + 1) * F (cartanh z))
        ((1 - z ^ 2) ^ N * (-(2 * ((N + 1 : ℕ) : ℂ) * z) * F (cartanh z) +
          deriv F (cartanh z))) z := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hne := disc_one_sub_sq_ne_zero hz
    have h1 : HasDerivAt (fun z : ℂ ↦ (1 - z ^ 2) ^ (N + 1))
        (((N + 1 : ℕ) : ℂ) * (1 - z ^ 2) ^ N * (-(2 * z))) z := by
      have := ((hasDerivAt_pow 2 z).const_sub 1).pow (N + 1)
      convert this using 1
      simp
    have h2 : HasDerivAt (fun z : ℂ ↦ F (cartanh z))
        (deriv F (cartanh z) * (1 / (1 - z ^ 2))) z :=
      (hF (cartanh z)).hasDerivAt.comp z (hasDerivAt_cartanh z hz)
    convert h1.mul h2 using 1
    rw [pow_succ]
    field_simp
    ring
  refine ⟨N + 1, (2 * N + 3) * A *
    Real.exp (N * Real.log 2 + B * (Real.pi + 2 * Real.log 2)), ?_, ?_⟩
  · intro z hz
    exact (hder z hz).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [(hder z hz).deriv]
    have hz' : ‖z‖ < 1 := by simpa using hz
    have key := norm_pow_mul_exp_cartanh_le hz' hB hN
    obtain ⟨hF1, hF2⟩ := hbound (cartanh z)
    set e := Real.exp (B * ‖cartanh z‖) with he
    have he0 : 0 ≤ e := (Real.exp_pos _).le
    have hmid : ‖-(2 * ((N + 1 : ℕ) : ℂ) * z) * F (cartanh z) + deriv F (cartanh z)‖ ≤
        (2 * N + 3) * A * e := by
      calc _ ≤ ‖-(2 * ((N + 1 : ℕ) : ℂ) * z) * F (cartanh z)‖ + ‖deriv F (cartanh z)‖ :=
            norm_add_le _ _
        _ = 2 * (N + 1) * ‖z‖ * ‖F (cartanh z)‖ + ‖deriv F (cartanh z)‖ := by
            rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_natCast]
            push_cast
            norm_num
        _ ≤ 2 * (N + 1) * 1 * (A * e) + A * e := by gcongr
        _ = (2 * N + 3) * A * e := by ring
    rw [norm_mul, norm_pow]
    calc ‖1 - z ^ 2‖ ^ N * ‖-(2 * ((N + 1 : ℕ) : ℂ) * z) * F (cartanh z) +
          deriv F (cartanh z)‖ ≤ ‖1 - z ^ 2‖ ^ N * ((2 * N + 3) * A * e) := by gcongr
      _ = (2 * N + 3) * A * (‖1 - z ^ 2‖ ^ N * e) := by ring
      _ ≤ _ := by gcongr

end Ising3D
