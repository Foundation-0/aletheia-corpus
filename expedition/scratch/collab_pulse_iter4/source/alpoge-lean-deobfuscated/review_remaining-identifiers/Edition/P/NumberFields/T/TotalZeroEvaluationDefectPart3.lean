/- Reading edition
Defines the total local evaluation defect at zero by summing section evaluation defects
over degrees from one through twice the total radius.
-/

import P.NumberFields.S.SaturatedFiltrationFiberBoundsPart3
import P.Auxiliary.E.EventualDegreeConditionFromDefect

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def totalZeroEvalDefect (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (ℓ : Nat.Primes) : ℝ :=
  ∑ e ∈ Finset.range (2 * E.degree2), (A.B.localMapDefect ℓ (EvaluationDefects.ev 0 (e + 1)) (E.sectionSubmodule (e + 1))).toReal

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
