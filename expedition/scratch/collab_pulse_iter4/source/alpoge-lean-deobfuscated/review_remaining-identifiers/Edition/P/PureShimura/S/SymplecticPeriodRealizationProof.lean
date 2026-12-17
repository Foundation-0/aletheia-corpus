/- Reading edition
Proves the explicit symplectic period realization statement by lifting a uniform
parameter-composition bound through a rational symplectic hypothesis.
-/

import P.PureShimura.U.UniformBoundFromParameterComposition
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.SpecialPoints.S.SymplecticPeriodRealizationBounds
import P.PureShimura.P.PeriodMapEffectiveStatements
import P.PureShimura.E.ExplicitWeightBasisStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds
open Matrix SymplecticModel
theorem symplectic_period_realization_explicit_holds (hBase44 : SubdataAndModularForms.boundedSymplecticBasisChange) : symplecticPeriodRealizationExplicit := fun m => .up (.ofA ⟨_, PureShimuraBounds2.SymplecticPeriods.symplectic_realization_witness m⟩ fun R b s => PureShimuraBounds2.SymplecticPeriods.exists_bounded_choice m R b s)
end PureShimura2.ModularFunctionBounds
