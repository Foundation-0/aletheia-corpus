/- Reading edition
Proves x log(1/x) ≤ 2√x and (1−x) log(1/(1−x)) ≤ x. Derives binary entropy at most 3√x for
small x and a resulting conditional entropy error bound.
-/

module
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates

theorem mul_log_inv_le_two_sqrt {x : ℝ} (h0 : 0 ≤ x) : x * Real.log x⁻¹ ≤ 2 * √x := by
  rcases h0.eq_or_lt with rfl | hx
  · simp
  · have hs : 0 < √x := Real.sqrt_pos.2 hx
    have hxs : x = √x ^ 2 := (Real.sq_sqrt h0).symm
    have hLogInv : Real.log x⁻¹ = 2 * Real.log (√x)⁻¹ := by
      conv_lhs => rw [hxs]
      rw [← inv_pow, Real.log_pow]
      push_cast
      ring
    have h1 : Real.log (√x)⁻¹ ≤ (√x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
    have hss : √x ^ 2 * (√x)⁻¹ = √x := by field_simp
    have hss' : x * (√x)⁻¹ = √x := by
      calc x * (√x)⁻¹ = √x ^ 2 * (√x)⁻¹ := by rw [← hxs]
        _ = √x := hss
    rw [hLogInv]
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]

theorem one_sub_mul_log_inv_le {x : ℝ} (h1 : x < 1) : (1 - x) * Real.log (1 - x)⁻¹ ≤ x := by
  have hp : 0 < 1 - x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hp)
  have hmul : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

private theorem binEntropy_le_three_sqrt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.binEntropy x ≤ 3 * √x := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  have ha := mul_log_inv_le_two_sqrt h0
  have hb := one_sub_mul_log_inv_le (x := x) (by linarith)
  rw [Real.log_inv] at ha hb
  have hsq : √x ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.mul_self_sqrt h0, Real.sqrt_nonneg x]

theorem entropy_error_le {x T u : ℝ} (h0 : 0 ≤ x) (hu : 0 ≤ u) (h12 : x ≤ 1 / 2) (hx : x ≤ 2 * u ^ 4)
    (hMulLe62 : x * T ≤ √x) : entropyScale x T ≤ 3 * u := by
  unfold entropyScale
  have hb := binEntropy_le_three_sqrt h0 h12
  have hsx : √x ≤ 2 * u ^ 2 := by
    rw [show 2 * u ^ 2 = √((2 * u ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u ^ 2)])
  rw [show 3 * u = √((3 * u) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith)

theorem mul_le_sqrt_of_sq_le_one {x T : ℝ} (h0 : 0 ≤ x) (hT : 0 ≤ T) (h : x * T ^ 2 ≤ 1) : x * T ≤ √x := by
  have hs : √x * T ≤ 1 := by
    rw [← Real.sqrt_one, ← Real.sqrt_sq hT, ← Real.sqrt_mul h0]
    exact Real.sqrt_le_sqrt h
  calc x * T = √x * (√x * T) := by rw [← mul_assoc, Real.mul_self_sqrt h0]
    _ ≤ √x * 1 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg x)
    _ = √x := mul_one _

end ZeroEstimates
