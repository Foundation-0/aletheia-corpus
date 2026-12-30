import Mathlib
import ZilberPink.ModularCurves.LocalCount.Relation
import ZilberPink.ModularCurves.LocalCount.MonomialCounts
import ZilberPink.ModularCurves.LocalCount.Rank

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.H

theorem H4_holds : ZilberPinkModularCurves.H.H4 :=
  ZilberPinkModularCurves.H.H4_of ZilberPinkModularCurves.H.H1a_holds ZilberPinkModularCurves.H.H1b_holds ZilberPinkModularCurves.H.H2_holds

end ZilberPinkModularCurves.H
