/- Reading edition
Combines integral and Thue corollaries with numerical estimates to obtain uniform
Ackermann bounds for torsion or height, bad reduction, and cyclic orbit period data.
-/

import P.Arithmetic.S.ShiftedSelfPowerGrowth
import P.Arithmetic.S.ShiftedDimensionBoundsFromTangentEstimates
import P.Periods.C.ConcreteEstimateInterfaces

namespace NumberFieldHeights4

open ArithmeticCore.V.Vojta ArithmeticCore.Effective PeriodLatticeRealization

def ExplicitAbelianHeightBounds : Prop := CanonicalHeightExists ∧ (TorsionOrHeightLowerBound fun g d => _root_.ack 9 (g + d + 5)) ∧
  (BadReductionHeightBound fun g d => _root_.ack 9 (g + d + 5)) ∧ CyclicOrbitPeriodBound fun g d => _root_.ack 9 (g + d + 5)

theorem abelian_bounds_of_integral_and_thue (h : ConcreteEstimates.IntegralAndThueCorollaries) : ExplicitAbelianHeightBounds := by
  obtain ⟨hCore, named, sizes, mono⟩ := h
  have good := ShiftedPowerIteration.power_isGrowthFunction
  have low := ShiftedPowerIteration.jump_iterate_mono 4
  generalize ShiftedPowerIteration.power2 = K at good low
  obtain ⟨a, b, c, -⟩ := named (fun t n => jump2 K (n + t)) (fun t n => jump2 K (n + t)) (ShiftedDimensionEstimates.auxiliaryValue2 good)
  have le (g d : ℕ) := ((sizes _ _).2 (jump2 K) good.jump2 (fun t n => (congrArg (jump2 K) (add_comm n t)).le)
    (fun t n => (congrArg (jump2 K) (add_comm n t)).le) g d).trans (low _)
  exact ⟨hCore, (mono _ _ le).1 a, (mono _ _ le).2.1 b, (mono _ _ le).2.2.1 c⟩

end NumberFieldHeights4
