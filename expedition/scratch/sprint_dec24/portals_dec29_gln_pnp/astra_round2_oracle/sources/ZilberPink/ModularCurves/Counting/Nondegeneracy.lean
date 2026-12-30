import Mathlib
import ZilberPink.ModularCurves.Counting.NondegeneracyOfAxSchanuel
import ZilberPink.ModularCurves.AxSchanuel.Main
import ZilberPink.ModularCurves.Counting.Curve

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.E

theorem E2_holds : ZilberPinkModularCurves.E.E2 :=
  ZilberPinkModularCurves.E.nondegeneracy_of_axSchanuel ZilberPinkModularCurves.I.axSchanuel_holds ZilberPinkModularCurves.E.E1a_holds

end ZilberPinkModularCurves.E
