import AbcConjecture.NumberFields.Elimination.Main
import AbcConjecture.NumberFields.AllDegrees.WittCalculus.Substitution.Evaluation
import AbcConjecture.NumberFields.AllDegrees.WittCalculus.Substitution.Degree
import AbcConjecture.NumberFields.AllDegrees.WittCalculus.Substitution.Index
import AbcConjecture.NumberFields.AllDegrees.WittCalculus.Substitution.GridSpan

namespace AbcNumberFields.DegreeFree.Calc

theorem gridSpan : GridSpan := gridSpan_of GridSub.substEval GridSub.substDegree GridSub.substIndex
  fun d n M p _ hp => BlockC.grid_expl d n M p hp _

open AbcFoundations.WittJets.WittPolynomials in
theorem gridSpanWith_min : GridSpanWith fun d n M => min (Elimination.gridBound d n M) (BlockC.gridSizeBound d n M) := by
  refine gridSpan_of GridSub.substEval GridSub.substDegree GridSub.substIndex fun d n M p _ => ?_
  rcases le_total (Elimination.gridBound d n M) (BlockC.gridSizeBound d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => Elimination.gridAt d n M p hp _ θ Q hθ
      (mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => BlockC.grid_expl d n M p hp _

end AbcNumberFields.DegreeFree.Calc
