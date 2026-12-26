/- Reading edition
Applies the tensor sublattice reduction result to establish the bounded tensor sublattice
property for the given tensor data and parameter δ.
-/

import P.Hypersurfaces.H.HypersurfaceReductionFrames
import P.Hypersurfaces.F.FinitelyGeneratedDerivationModels
set_option autoImplicit false

namespace SmoothHypersurfaces2
theorem bounded_tensor_sublattice : ExistsDerivationStableFiniteModel := fun _ _ _ _ _ _ _ T δ => DerivationStableSubalgebras.exists_fg_fraction_model_for_derivations T δ
end SmoothHypersurfaces2
