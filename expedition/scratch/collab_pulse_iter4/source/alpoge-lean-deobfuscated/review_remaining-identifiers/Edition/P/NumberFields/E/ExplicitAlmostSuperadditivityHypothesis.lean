/- Reading edition
Defines the almost superadditivity hypothesis for rule systems satisfying stage and
placement conditions above an explicit number field threshold.
-/

import P.NumberFields.S.ScaledLatticeRealizationAndFrobeniusData
import P.NumberFields.E.ExplicitAbcParametersAndBoundPredicates

namespace ArithmeticCore.NumberFields.ExplicitAbc
open AuxiliaryTheory NumberField

def LatticeRealizationOfStageHypotheses : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : RuleSystem) (s :
    CoordinateModels.InfiniteDepthScaling)
    (m : ℕ) (J : ℝ),
  E.LiftedConstraints.satisfiesStageHypotheses T s m → hasAtMostOnePlacement T →
      fieldErrorTerm (projectiveExponent T.n) (stageCoefficient T.n m) F ≤ J →
    PrimeApproximationForRuleSystem F T s m (stageCoefficient T.n m) J

end ArithmeticCore.NumberFields.ExplicitAbc
