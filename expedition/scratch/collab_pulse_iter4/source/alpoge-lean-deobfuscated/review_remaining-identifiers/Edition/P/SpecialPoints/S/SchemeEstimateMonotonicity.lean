/- Reading edition
Shows that the scheme estimate persists under pointwise enlargement of its bounding
function using positivity of the field degree over ℚ.
-/

import P.SpecialPoints.G.GroundScaleGrowthAndExpansion
import P.SpecialPoints.M.MatrixReductionAndIntegralSizeCriteria

set_option autoImplicit false
namespace PureShimuraBounds2.J
open PureShimura2
theorem scheme_field_estimate_mono (S : Scheme2) : MonotoneInScale fun F => Z.uniformIntegralSizeFromHeight F S := fun F G l h D R s y k _ r a b => by
  obtain ⟨p, t, u, v⟩ := h D R s y k r a b
  have o : (1 : ℝ) ≤ Module.finrank ℚ k + 2 := by have := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k); linarith
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ o (l R)) (le_of_mul_le_mul_left (by rwa [mul_zero]) (pow_pos (one_pos.trans_le o) (F R)) : 0 ≤ r + 1)
  exact ⟨p.trans e, t, u, fun i => ⟨(v i).1, (v i).2.1, fun σ => ((v i).2.2 σ).trans (Real.exp_le_exp.2 e)⟩⟩
end PureShimuraBounds2.J
