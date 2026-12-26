/- Reading edition
Removes the companion hypothesis at each induction step. The product recurrence gives the degree
bound 2 ^ ex n. Monotonicity in the degree bound permits replacing it by 2 ^ (2 ^ (n + 10)).
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.D.DoubleExponentialInductionBounds
set_option autoImplicit false
namespace UniformPoints2.BasisDegreeRecurrence.C
theorem mono {v : Prop} {n B B' : ℕ} (h : UniformPoints2.C.UniformBasisDegreeBound v n B) (l : B ≤ B') : UniformPoints2.C.UniformBasisDegreeBound v n B' := by
  repeat intro _
  refine Exists.imp (fun m a => ⟨a.1.trans l, a.2⟩) (?_ : ∃ m ≤ B, _)
  apply h <;> assumption
theorem all (hBasisDegreeStep : UniformPoints2.C.BasisDegreeInductionStep) (hRemoveCompanion : UniformPoints2.C.RemoveCompanionHypothesis) : UniformPoints2.C.DoubleExponentialBasisBound := fun n => mono (pow_ex_of_product_recurrence (fun n b m z h => hRemoveCompanion _ _ (hBasisDegreeStep n b m z h)) n) (pow_ex_le_double_exponential n)
end UniformPoints2.BasisDegreeRecurrence.C
