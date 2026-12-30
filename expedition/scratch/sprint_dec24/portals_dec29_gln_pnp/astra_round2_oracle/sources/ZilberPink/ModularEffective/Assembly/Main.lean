import Mathlib
import ZilberPink.ModularEffective.Assembly.Reduction
import ZilberPink.ModularEffective.Geometric.WeakZilberPinkData

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective.Final

theorem leaves : Leaves := leaves_of C.weakZilberPink_of_modularLogarithms
theorem GEOn_holds : WeaklyOptimalDegreeBound := (geo_and_pilaWilkie_and_optimalBound_of_leaves leaves).1
theorem PW_holds : PW := (geo_and_pilaWilkie_and_optimalBound_of_leaves leaves).2.1
theorem OPTn_holds : OptimalSubvarietyBoundOfAbc := (geo_and_pilaWilkie_and_optimalBound_of_leaves leaves).2.2

end ModularEffective.Final
