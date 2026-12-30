import Mathlib
import ZilberPink.ModularCurves.LocalBranches.Cusp
import ZilberPink.ModularCurves.LocalBranches.LocalToGlobal
import ZilberPink.ModularCurves.JInvariant.LatticeJInvariant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.P

theorem P4a_holds : P4a := LocalBranches.P4a_of_J3c ZilberPinkModularCurves.J.J3c_holds

theorem P4b_holds : P4b := LocalBranches.cuspNeighbourhood_of_jInvariant ZilberPinkModularCurves.J.J3c_holds

theorem P4_holds : P4 := P4_of_J3 ZilberPinkModularCurves.J.J3_holds

theorem P5_holds : P5 := P5_of_P4 ZilberPinkModularCurves.J.J1_holds ZilberPinkModularCurves.J.J2_holds P4_holds

end ZilberPinkModularCurves.P
