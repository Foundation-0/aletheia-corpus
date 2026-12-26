/- Reading edition
Derives the polynomial height bound for algebraic complex structure matrices from its adic
lift version by enlarging the exponent by a term 2·3^(m²).
-/

import P.PureShimura.C.ComplexStructureEntryBoundTransfer
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.T.ThetaHeightAndGradedFamilyStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FurtherProperties.IsCompatibleProjection
open Matrix Complex
theorem complex_structure_bound_of_adic (h : SubdataAndModularForms.complexStructureEntryHeightBound) : PureShimura2.FurtherProperties.complexStructureEntryHeightBound := fun m => by
  obtain ⟨c, h⟩ := h m
  refine ⟨c + 2 * 3 ^ m ^ 2, fun Q A U B q a s u => (h Q A U B q a s u).imp fun d e => ⟨e.1, e.2.1.trans
    (Nat.pow_le_pow_right (by omega) (by omega)), fun i j => ⟨?_, (e.2.2 i j).2⟩⟩⟩
  have l : Real.log 2 ≤ Real.log (B + 2) := Real.log_le_log two_pos (le_add_of_nonneg_left B.cast_nonneg)
  have hLogTwoLower := Real.log_two_gt_d9
  have c0 : (0 : ℝ) ≤ c * Real.log (B + 2) := mul_nonneg c.cast_nonneg (by linarith)
  have c1 : (3 : ℝ) ^ m ^ 2 ≤ 2 * 3 ^ m ^ 2 * Real.log (B + 2) := by nlinarith [show (0 : ℝ) < 3 ^ m ^ 2 by positivity]
  have c2 : (0 : ℝ) < 3 ^ m ^ 2 := by positivity
  exact bounded_algebraic_entry_transfer a s (fun v b => (u v b).2.1) (W.CramerKernelSpan.mono (e.2.2 i j).1 (by push_cast; linarith)) (by push_cast; linarith)
end PureShimura2.FurtherProperties.IsCompatibleProjection
