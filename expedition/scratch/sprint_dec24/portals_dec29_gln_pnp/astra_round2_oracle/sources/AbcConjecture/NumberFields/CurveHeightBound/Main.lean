import AbcConjecture.NumberFields.CurveHeightBound.FromIntegralPoint
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.IntegralPoint
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.ComputableFieldConstants
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.DataInhabited

namespace AbcNumberFields.D

def curveConst : ℕ → ℕ → ℕ → ℕ := A0D integralPointConst

theorem curveBoundAt : CurveBoundAt curveConst := curveBoundAt_of_point pointStage

theorem curveBound : CurveBound := curveBound_of_point pointStage

private theorem computable_integralPointConst :
    Computable fun q : ℕ × ℕ × ℕ => integralPointConst q.1 q.2.1 q.2.2 := by
  unfold integralPointConst
  exact computable_mul₃ (computable_const₂ 100) (cpow (computable_add₂ (computable_add₂ (computable_mul₃ Computable.fst (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)) (computable_const₂ 2)) (computable_const₂ 3))

theorem curveBoundEff : CurveBoundEff :=
  curveBoundEff_of_point pointStage computable_fieldConst computable_integralPointConst

theorem curveHeightBound_uniform : HypD.CurveUnif := curveHeightBound_uniform_of_pointStage pointStage

theorem curveHeightBound_effective : HypD.CurveEff :=
  curveHeightBound_effective_of_pointStage pointStage computable_fieldConst computable_integralPointConst

end AbcNumberFields.D
