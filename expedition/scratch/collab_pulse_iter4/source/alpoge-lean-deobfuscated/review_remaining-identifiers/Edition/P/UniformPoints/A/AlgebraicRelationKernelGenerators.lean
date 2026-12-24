/- Reading edition
Packages the composition construction and main reduction for algebraic relation bounds
into the bounded seminorm kernel generator statement.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.UniformPoints.E.EffectiveNullstellensatzDegreeBounds
set_option autoImplicit false

namespace UniformPoints2.ArithmeticFrameBounds

theorem rel : UniformPoints2.ComputableRelationDegreeForRatios := ⟨_, AlgebraicRelationBounds.computable_degree_bound, fun _ _ _ _ _ _ hN X L _ _ ξ a b c h ha hb => AlgebraicRelationBounds.reduction_main hN X L ξ a b c h ha hb⟩

end UniformPoints2.ArithmeticFrameBounds
