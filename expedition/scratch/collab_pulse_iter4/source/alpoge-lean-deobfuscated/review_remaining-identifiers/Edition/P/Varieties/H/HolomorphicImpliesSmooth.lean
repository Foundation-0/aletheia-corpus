/- Reading edition
Proves that a complex differentiable map on an open subset of a finite dimensional space
is infinitely smooth there, using line derivative analyticity from coefficient estimates.
-/

import P.Varieties.S.Sl2WeightsAndHiggsCurvature
import P.Varieties.H.HolomorphicCoefficientEstimates
set_option autoImplicit false

namespace ProjectiveVarieties2.OperatorModel

theorem holomorphicContDiff : HolomorphicContDiff := fun _ _ _ _ _ _ _ _ f _ o d => contDiffOn_infty.2 fun n => HolomorphicEstimates.contDiffOn_of_differentiableOn2 o n f d

end ProjectiveVarieties2.OperatorModel
