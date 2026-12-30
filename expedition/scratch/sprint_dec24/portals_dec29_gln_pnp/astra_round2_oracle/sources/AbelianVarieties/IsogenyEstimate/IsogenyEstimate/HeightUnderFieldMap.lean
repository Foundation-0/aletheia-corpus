import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Assembly
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.HeightFieldIndependence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument

theorem heightMapInvariant_holds : IsogenyEstimate.TranscendenceArgument.IsogenyAssembly.HeightMapInvariant :=
  fun F E _ _ _ _ φ x => IsogenyEstimate.G.htBridge_hb2 F E φ x

end IsogenyEstimate.TranscendenceArgument
