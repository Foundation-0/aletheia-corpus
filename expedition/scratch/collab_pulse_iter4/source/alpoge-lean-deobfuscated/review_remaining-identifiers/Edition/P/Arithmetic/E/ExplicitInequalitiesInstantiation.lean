/- Reading edition
Instantiates the general tangent and height inequality assembly at the concrete computable
growth function using the verified counting, rational-extension, rational-place, and
growth-amplification prerequisites.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements
import P.Arithmetic.C.ComputableGrowthBoundsAssembly
import P.Arithmetic.H.HeightBoundsFromEffectiveGate
import P.Vojta.C.ComputabilityOfGrowthAmplification
import P.Vojta.B.BoundedIntegerPolynomialClosure

namespace ArithmeticCore.TangentBounds

open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm

theorem inequalities_hold_above_const (s : TangentBoundReductionSteps) : HoldsAbove const fun H =>
    SmallTangentFrameBound H ∧ SingleTangentLogSumBound H ∧ ProjectiveTangentHeightBound H ∧ MultilinearTangentBound H :=
  arithmetic_estimates_after_four_jumps s HeightBoundAssembly.counting_prerequisites HeightBoundAssembly.rational_extension_prerequisites HeightBoundAssembly.rational_place_prerequisites ExplicitGrowthBounds.combined_computable_growth_bound.1 ExplicitGrowthBounds.combined_computable_growth_bound.2.2

theorem explicit_inequalities_of_auxiliary_estimates (s : TangentBoundReductionSteps) : ExplicitInequalities2 :=
  explicit_inequalities_of_prerequisites s HeightBoundAssembly.counting_prerequisites HeightBoundAssembly.rational_extension_prerequisites HeightBoundAssembly.rational_place_prerequisites computable_amplify_growth ExplicitGrowthBounds.combined_computable_growth_bound

end ArithmeticCore.TangentBounds
