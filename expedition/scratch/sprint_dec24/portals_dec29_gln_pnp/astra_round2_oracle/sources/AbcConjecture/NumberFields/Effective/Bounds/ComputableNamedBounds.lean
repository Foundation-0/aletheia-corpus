import AbcConjecture.NumberFields.Effective.Bounds.StatementNamedBounds
import AbcConjecture.NumberFields.Effective.Bounds.ComputableCalculus
import AbcConjecture.NumberFields.Effective.Bounds.ComputableBounds

namespace AbcNumberFields.E.Bounds
open AbcNumberFields AbcNumberFields.E AbcNumberFields.UniformInequality

theorem compCalc : CompCalc := by
  have hC := compSzC compPow compClosure
  refine ⟨(cpow (computable_const₂ 2) (cpow (computable_const₂ 2) (computable_add₂ (computable_mul₃ (computable_const₂ 100000) Computable.id) (computable_const₂ 100000)))).of_eq fun m => rfl,
    fun D P hD hP => ?_⟩
  have hmq : Computable (mqF D P) :=
    (hP.comp (computable_mul₃ (computable_mul₃ (computable_const₂ 2) Computable.id) (hD.comp (computable_mul₃ (computable_const₂ 20) (cpow Computable.id (computable_const₂ 4)))))).of_eq
      fun k => rfl
  have hcq : Computable (cqF (mqF D P)) := (computable_mul₃ (computable_add₂ (hmq.comp hC) (computable_const₂ 1)) hC).of_eq fun k => rfl
  exact (cpow (computable_mul₃ (computable_mul₃ (computable_const₂ (10 ^ 4)) (cpow Computable.id (computable_const₂ 8)))
    (computable_add₂ (hcq.comp (computable_mul₃ (computable_const₂ 1000) (cpow Computable.id (computable_const₂ 8)))) (computable_const₂ 1))) (computable_const₂ 2)).of_eq fun k => rfl

end AbcNumberFields.E.Bounds
