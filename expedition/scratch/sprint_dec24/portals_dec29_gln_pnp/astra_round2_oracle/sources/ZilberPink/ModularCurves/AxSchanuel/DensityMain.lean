import Mathlib
import ZilberPink.ModularCurves.AxSchanuel.Density
import ZilberPink.ModularCurves.LocalBranches.Main

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I

theorem I2_holds : ZilberPinkModularCurves.I.I2 :=
  ZilberPinkModularCurves.I.density_of_pointNeighbourhood ZilberPinkModularCurves.P.P4a_holds

end ZilberPinkModularCurves.I
