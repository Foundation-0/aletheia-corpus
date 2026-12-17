/- Reading edition
Specializes a general lifting result to the polynomial data and initial point required by
the valuation lifting principle.
-/

import P.Hypersurfaces.H.HypersurfaceReductionFrames
import P.Hypersurfaces.E.EtaleLiftsAndSpecialization

set_option autoImplicit false
namespace SmoothHypersurfaces2

theorem etale_lift : Lift := fun k R ι _ _ _ _ _ _ _ _ _ P u x₀ h => EtaleLiftsAndJacobian.exists_specialization_to_base_with_unit k R ι P u x₀ h

end SmoothHypersurfaces2
