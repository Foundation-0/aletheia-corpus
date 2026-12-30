import Mathlib
import ZilberPink.ModularCurves.JInvariant.Lemmas
import ZilberPink.ModularCurves.JInvariant.ModularPolynomial
import ZilberPink.ModularCurves.JInvariant.LatticeJInvariant
import ZilberPink.ModularCurves.JInvariant.Surjectivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.J

theorem BlockJ_holds : ZilberPinkModularCurves.J.BlockJ :=
  ⟨ZilberPinkModularCurves.J.J1_holds, ZilberPinkModularCurves.J.J2_holds, ZilberPinkModularCurves.J.J3_holds, ZilberPinkModularCurves.J.modularPolynomial_holds, ZilberPinkModularCurves.J.J5_holds⟩

end ZilberPinkModularCurves.J
