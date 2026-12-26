/- Reading edition
States that eligible stages with at most one placement per rule admit lattice realizations
above an explicit number-field-dependent threshold.
-/

import P.NumberFields.S.ScaledWittComparisonAndGradeExposure
import P.NumberFields.E.ExplicitAbcParametersAndBounds

namespace ArithmeticCore.NumberFields.ExplicitAbc
open AuxiliaryTheory NumberField

def LatticeRealizationOfStageHypotheses : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : RuleSystem) (s :
    CoordinateModels.InfiniteDepthScaling) (m : ℕ) (J : ℝ),
  E.LiftedConstraints.satisfiesStageHypotheses T s m → hasAtMostOnePlacement T →
      fieldErrorTerm (projectiveExponent T.n) (latticeRealizationSize T.n m) F ≤ J →
    PrimeApproximationForRuleSystem F T s m (latticeRealizationSize T.n m) J

end ArithmeticCore.NumberFields.ExplicitAbc
