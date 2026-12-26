import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Projection

/-- The scalar projection obstruction, conditional on three geometric inequalities. -/
theorem weighted (A l B r T V q u j h Z : ℝ)
    (hl : 0 < l) (hB : 0 ≤ B) (hj : 0 ≤ j)
    (ht : 0 ≤ T) (hh : -j ≤ h) (ha : A = l+h)
    (tr : A*(l*(1+T)-B)/2 - (h+j+l*T)^2/8 ≤ l * r)
    (var : V ≤ q*h - h^2 + (q+u)*j)
    (upper : 6*l*r ≤ 2*l*((1+3*T)*A+3*Z/2)+V)
    (total : B ≤ Z)
    (d : ℝ) (dd : q+3*Z+2*j-(1-9*T/2)*l ≤ d) :
    (1-3*T-3*T^2/4)*l^2 ≤ (6*Z+j)*l + u*j + d^2 := by
  rw [ha] at tr upper
  have hjh : 0 ≤ h+j := by linarith
  have hz : 0 ≤ Z-B := by linarith
  have hd' : 0 ≤ d-(q+3*Z+2*j-(1-9*T/2)*l) := by linarith
  have h1 : 0 ≤ (Z-B)*l := by positivity
  have h2 : 0 ≤ (Z-B)*(h+j) := by positivity
  have h3 : 0 ≤ (d-(q+3*Z+2*j-(1-9*T/2)*l))*(h+j) := by positivity
  have h4 : 0 ≤ B*j := by positivity
  have h5 : 0 ≤ T*j*l := by positivity
  linarith only [tr, upper, var, h1, h2, h3, h4, h5, sq_nonneg j, sq_nonneg (h+j-2*d)]
end Projection
#print axioms Projection.weighted

namespace Projection
/-- Radial endpoint estimate after clearing positive denominators. -/
theorem endpoint (D U M E : ℝ) (diam : 1 ≤ 4*D)
    (hh : (D-M)*(1+U)*(1-U) ≤ 2*U*D*(1-U)+2*(U*M+E)*(1+U)) :
    (1-U)^2 ≤ 4*M*(1+U)^2 + 8*E*(1+U) := by
  have pos := mul_nonneg (sub_nonneg.mpr diam) (sq_nonneg (1-U))
  linarith only [hh, pos]

/-- A larger left coefficient, a longer radius, or smaller losses cannot
    invalidate a strict interval rejection. Here radius denotes F times λ. -/
theorem reject (L radius c cActual b bActual d dActual : ℝ)
    (hL : 0 < L) (hr : L ≤ radius)
    (hc : c ≤ cActual) (hb : bActual ≤ b) (hd : dActual ≤ d)
    (hd0 : 0 ≤ d) (hc0 : 0 ≤ c)
    (gap : b*L+d < c*L^2)
    (necessary : cActual*radius^2 ≤ bActual*radius+dActual) : False := by
  have hr0 := lt_of_lt_of_le hL hr
  have small : c*radius^2 ≤ b*radius+d := by
    linarith only [necessary, mul_le_mul_of_nonneg_right hc (sq_nonneg radius),
      mul_le_mul_of_nonneg_right hb hr0.le, hd]
  have comp := mul_le_mul_of_nonneg_left small hL.le
  have wide := mul_lt_mul_of_pos_left gap hr0
  have higher : b*radius*L + d*L < c*L*radius^2 := by
    have nonneg := mul_nonneg hd0 (sub_nonneg.mpr hr)
    have aux := mul_nonneg (mul_nonneg (mul_nonneg hc0 hL.le) hr0.le) (sub_nonneg.mpr hr)
    linarith only [aux, nonneg, wide]
  linarith only [comp, higher]
end Projection
#print axioms Projection.endpoint
#print axioms Projection.reject
