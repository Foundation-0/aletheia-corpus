module
public import Physics.Scalar.Spectrum
@[expose] public section
noncomputable section
namespace Settling
def angle (H τ : ℝ) : ℝ := Real.arctan (Real.sinh (H*τ))

theorem clock (H τ : ℝ) : Real.cos (angle H τ) = (Real.cosh (H*τ))⁻¹ ∧
    Real.sin (angle H τ) = Real.sinh (H*τ) * (Real.cosh (H*τ))⁻¹ := by
  have r : Real.sqrt (1+Real.sinh (H*τ)^2) = Real.cosh (H*τ) := by
    rw [show 1+Real.sinh (H*τ)^2 = Real.cosh (H*τ)^2 by rw [Real.cosh_sq]; ring,
      Real.sqrt_sq (Real.cosh_pos _).le]
  constructor
  · rw [angle,Real.cos_arctan,r,one_div]
  · rw [angle,Real.sin_arctan,r,div_eq_mul_inv]
end Settling
set_option maxHeartbeats 2400000

def X (H t : ℝ) := Real.cos (Settling.angle H t)
def Y (H t : ℝ) := Real.sin (Settling.angle H t)


  linear_combination -(a*H^2*X H t)*q

private theorem interpolation (e₀ e₁ e₂ e₃ o₀ o₁ o₂ : ℝ)
    (z : ∀ x y : ℝ, 0 < x → x^2+y^2=1 →
      e₀+e₁*x+e₂*x^2+e₃*x^3+(o₀+o₁*x+o₂*x^2)*y = 0) :
