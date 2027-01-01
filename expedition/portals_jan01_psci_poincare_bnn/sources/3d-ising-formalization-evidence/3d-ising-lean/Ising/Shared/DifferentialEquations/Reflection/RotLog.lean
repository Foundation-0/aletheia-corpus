import Ising.Shared.Foundations.Prelude

/-!
# The rotated logarithm `L(z) = log(iz) - iπ/2`

A branch of the logarithm whose cut is the upward imaginary half-axis `i[0, ∞)` instead of the
negative real axis. It is the real logarithm on the positive reals, it is holomorphic across
the negative reals, where `L(-x) = log x - iπ`, and its imaginary part lies in `(-3π/2, π/2]`.
Composed with `w ↦ a - w`, `a` real, its only cut is the downward vertical ray from `a`: a
term `(a - w)^λ log^k(a - w)` written with `L` continues from the real segment to the left of
`a` through the closed upper half-plane to the real segment to the right of `a`.

* `bypassRotLog` — the function `L`;
* `bypassRotLog_re`, `bypassRotLog_abs_im_le` — `Re L(z) = log |z|` and `|Im L(z)| ≤ 3π/2`;
* `bypassRotLog_ofReal_pos`, `bypassRotLog_ofReal_neg` — the values on the real axis;
* `bypassRotLog_differentiableAt` — `L` is holomorphic off `i[0, ∞)`;
* `bypassRotLog_norm_le` — moderate growth at `0`: `|L(z)| ≤ (1 + 3π/2)/|z|` for `0 < |z| < 1`.
-/

noncomputable section

namespace Ising3D

/-- The rotated logarithm `L(z) = log(i z) - i π/2`: the branch of the logarithm that is real on the
positive reals and holomorphic off the ray `i[0, ∞)`. -/
def bypassRotLog (z : ℂ) : ℂ := Complex.log (Complex.I * z) - Complex.I * (Real.pi / 2)

/-- The real part of the rotated logarithm is `log ‖z‖`. -/
theorem bypassRotLog_re (z : ℂ) : (bypassRotLog z).re = Real.log ‖z‖ := by
  simp [bypassRotLog, Complex.log_re]

/-- On the positive real axis the rotated logarithm is the real logarithm: `L(x) = log x` for
`x > 0`. -/
theorem bypassRotLog_ofReal_pos {x : ℝ} (hx : 0 < x) : bypassRotLog x = (Real.log x : ℂ) := by
  have harg : Complex.arg (Complex.I * x) = Real.pi / 2 := by
    rw [mul_comm, Complex.arg_ofReal_mul hx, Complex.arg_I]
  apply Complex.ext
  · simp [bypassRotLog, Complex.log_re, abs_of_pos hx]
  · simp [bypassRotLog, Complex.log_im, harg]

/-- On the negative real axis the rotated logarithm is the continuation of the real logarithm
through the lower half-plane: `L(-x) = log x - π i` for `x > 0`. -/
theorem bypassRotLog_ofReal_neg {x : ℝ} (hx : 0 < x) :
    bypassRotLog (-(x : ℂ)) = (Real.log x : ℂ) - Real.pi * Complex.I := by
  have harg : Complex.arg (-(Complex.I * (x : ℂ))) = -(Real.pi / 2) := by
    rw [← neg_mul, mul_comm, Complex.arg_ofReal_mul hx, Complex.arg_neg_I]
  apply Complex.ext
  · simp [bypassRotLog, Complex.log_re, abs_of_pos hx]
  · simp [bypassRotLog, Complex.log_im, harg]
    ring

/-- The rotated logarithm is holomorphic at every point off its cut `i[0, ∞)`, that is, at every `z`
with `Im z < 0` or `Re z ≠ 0`. -/
theorem bypassRotLog_differentiableAt {z : ℂ} (hz : z.im < 0 ∨ z.re ≠ 0) :
    DifferentiableAt ℂ bypassRotLog z := by
  have hs : Complex.I * z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      Complex.mul_im, zero_add]
    rcases hz with h | h
    · left; linarith
    · right; exact h
  exact ((differentiableAt_id.const_mul Complex.I).clog hs).sub_const _

/-- The imaginary part of the rotated logarithm is `arg(i z) - π/2 ∈ (-3π/2, π/2]`, so
`|Im L(z)| ≤ 3π/2`. -/
theorem bypassRotLog_abs_im_le (z : ℂ) : |(bypassRotLog z).im| ≤ 3 * Real.pi / 2 := by
  have h1 := Complex.neg_pi_lt_arg (Complex.I * z)
  have h2 := Complex.arg_le_pi (Complex.I * z)
  have : (bypassRotLog z).im = Complex.arg (Complex.I * z) - Real.pi / 2 := by
    simp [bypassRotLog, Complex.log_im]
  rw [this, abs_le]
  constructor <;> linarith [Real.pi_pos]

/-- Moderate growth of the rotated logarithm at `0`: `‖L(z)‖ ≤ (1 + 3π/2)/‖z‖` for `0 < ‖z‖ < 1`,
because `|log ‖z‖| ≤ 1/‖z‖` there and `|Im L(z)| ≤ 3π/2 ≤ (3π/2)/‖z‖`. -/
theorem bypassRotLog_norm_le {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    ‖bypassRotLog z‖ ≤ (1 + 3 * Real.pi / 2) / ‖z‖ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hre : |(bypassRotLog z).re| ≤ 1 / ‖z‖ := by
    rw [bypassRotLog_re, abs_of_nonpos (Real.log_nonpos hn.le hz1.le)]
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.2 hn)
    rw [one_div, Real.log_inv] at h1
    rw [one_div]
    linarith
  have him := bypassRotLog_abs_im_le z
  have hinv : 1 ≤ 1 / ‖z‖ := by rw [le_div_iff₀ hn]; linarith
  calc ‖bypassRotLog z‖ ≤ |(bypassRotLog z).re| + |(bypassRotLog z).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 / ‖z‖ + 3 * Real.pi / 2 * (1 / ‖z‖) := by
        have : 3 * Real.pi / 2 ≤ 3 * Real.pi / 2 * (1 / ‖z‖) :=
          le_mul_of_one_le_right (by positivity) hinv
        linarith
    _ = (1 + 3 * Real.pi / 2) / ‖z‖ := by ring

end Ising3D
