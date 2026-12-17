import Conjectures.Asides.Xkcd2529Tail
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # A polynomial detector for a positive number of rich lines

Use the Chebyshev recurrence directly, so that it can also be applied to
tables of moments. The energy identity bounds the polynomial on [-1,1].
-/

namespace MarbleWalk.Approx
noncomputable section

def T (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | d+2 => 2*x*T x (d+1) - T x d

private theorem invariant (x : ℝ) (d : ℕ) :
    T x d ^2 + T x (d+1)^2 - 2*x*T x d*T x (d+1) = 1-x^2 := by
  induction d with
  | zero => rw [T,T];ring
  | succ d ih =>
    rw [T.eq_3]
    linear_combination ih

theorem T_small {x : ℝ} (h : |x| ≤ 1) (d : ℕ) : |T x d| ≤ 1 := by
  rcases h.eq_or_lt with hx | hx
  · have e : x^2 = 1 := by rw [← sq_abs,hx,one_pow]
    induction d with
    | zero => simp [T]
    | succ d ih =>
      have he : T x (d+1) = x*T x d := by
        apply sub_eq_zero.mp
        apply sq_eq_zero_iff.mp
        linear_combination invariant x d + (T x d ^ 2 - 1)*e
      rw [he,abs_mul,hx,one_mul]
      exact ih
  have hpos : 0 < 1-x^2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow]
  apply le_of_mul_le_mul_left _ hpos
  linear_combination invariant x d + sq_nonneg (T x (d+1) - x*T x d)

private theorem explicit_T {g x : ℝ} (hg : 0 < g) (he : 2*x = g + g⁻¹) (d : ℕ) :
    2*T x d = g^d + (g⁻¹)^d := by
  induction d using Nat.twoStepInduction with
  | zero => norm_num [T]
  | one => simpa [T] using he
  | more d ih ih' =>
    rw [T,show 2 * (2*x*T x (d+1)-T x d) = 2*x*(2*T x (d+1))-2*T x d by ring,
      he,ih,ih',pow_succ g (d+1),pow_succ g d,pow_succ g⁻¹ (d+1),pow_succ g⁻¹ d]
    have e : g*g⁻¹ = 1 := mul_inv_cancel₀ hg.ne'
    linear_combination (g^d+(g⁻¹)^d)*e

def arg (B x : ℝ) := (B+1-2*x)/(B-1)

private theorem scale_ratio {B : ℝ} (h : 1 < B) :
    ∃ g : ℝ, 0 < g ∧ 2*arg B 0 = g+g⁻¹ ∧ 2/Real.sqrt B ≤ Real.log g := by
  let r := Real.sqrt B
  have he : r^2 = B := Real.sq_sqrt (by linarith)
  have hr : 1 < r := by nlinarith [show 0 ≤ r from Real.sqrt_nonneg _]
  have hp : 0 < r := by linarith
  have hm : 0 < r-1 := by linarith
  have hl : 1/r < 1 := (div_lt_one hp).mpr hr
  refine ⟨(r+1)/(r-1),by positivity,?_,?_⟩
  · rw [arg,inv_div]
    have hB : 0 < B-1 := by linarith
    field_simp
    rw [← he]
    ring
  have e := Real.sum_range_le_log_div (by positivity) hl 1
  rw [Finset.sum_range_one,show (1+1/r)/(1-1/r) = (r+1)/(r-1) by field_simp] at e
  norm_num at e
  change 2/r ≤ _
  rw [div_eq_mul_inv]
  linarith

theorem T_large {B : ℝ} (h : 1 < B) (d : ℕ) :
    Real.exp (2*d/Real.sqrt B) ≤ 2*T (arg B 0) d := by
  obtain ⟨g,hg,he,hl⟩ := scale_ratio h
  rw [explicit_T hg he]
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  rw [← Real.exp_log (pow_pos hg d), Real.log_pow, Real.exp_le_exp,mul_comm (2:ℝ), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)

end
end MarbleWalk.Approx
