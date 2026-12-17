/- Reading edition
Establishes the twisted torsion fiber height bound statement by discarding unneeded
hypotheses from the result that small-equation subspaces admit spanning sets of
polynomially bounded integer vectors.
-/

import P.SpecialPoints.E.EffectiveStabilizerBoundFramework
import P.PureShimura.H.HeightBoundedSubspaceDescent

set_option autoImplicit false
namespace PureShimura2.LinearGroup.HeightBoundedSubspaces
theorem twisted_torsion_fiber_bound : PureShimuraBounds2.EffectiveStabilizerBounds.AuxiliaryDimensionWitnessBound := fun _ _ b l => PureShimuraBounds2.Setup6.ignoreExtra (span_bound_of_cutout_bound b l)
end PureShimura2.LinearGroup.HeightBoundedSubspaces
