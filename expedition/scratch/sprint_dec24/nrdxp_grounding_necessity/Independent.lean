import Grounding

namespace LPI342

open Grounding

variable {X Y E Z : Type*} [Fintype X] [Fintype Y] [Fintype E] [Fintype Z]

/-- The gap between forward and reverse information is an exact difference of residuals. -/
theorem informationDifference (P : FinDist (X × Y × Z)) :
    I P.margXY - I P.margXZ = I_cond P.swapLast - I_cond P := by
  linarith [I_chain_rule P, I_chain_rule_swap P]

/-- The unused incoming budget is exactly the information lost by the output. -/
theorem sideBudgetGap (P : FinDist (X × (Y × E) × Z)) (h : P.IsMarkov) :
    I_cond P.margXYE - (I P.margXZ - I P.margX_Y) = I_cond P.swapLast := by
  have hdiff := informationDifference P
  have hinc := I_chain_rule P.margXYE
  have hzero := I_cond_eq_zero_of_isMarkov h
  change I P.margXY = I P.margX_Y + I_cond P.margXYE at hinc
  linarith

/-- The ceiling is attained exactly when the output is sufficient for the input pair. -/
theorem sideBudgetEquality (P : FinDist (X × (Y × E) × Z)) (h : P.IsMarkov) :
    (I P.margXZ - I P.margX_Y = I_cond P.margXYE) ↔ P.swapLast.IsMarkov := by
  rw [← I_cond_eq_zero_iff_isMarkov]
  have hgap := sideBudgetGap P h
  constructor <;> intro heq <;> linarith

#print axioms LPI342.informationDifference
#print axioms LPI342.sideBudgetGap
#print axioms LPI342.sideBudgetEquality

end LPI342
