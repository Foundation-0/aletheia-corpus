import Mathlib
import ZilberPink.ModularCurves.AxSchanuel.CountableExceptions
import ZilberPink.ModularCurves.AxSchanuel.CuspExtension

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I

theorem I6_holds : ZilberPinkModularCurves.I.I6 := ArcEstimate.I6_of_CuspExt CuspExt_holds

end ZilberPinkModularCurves.I
