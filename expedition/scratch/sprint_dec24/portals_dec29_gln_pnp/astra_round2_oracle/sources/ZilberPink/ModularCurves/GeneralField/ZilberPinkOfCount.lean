import Mathlib
import ZilberPink.ModularCurves.GeneralField.CoreImplication
import ZilberPink.ModularCurves.GeneralField.ZilberPinkOfCore
import ZilberPink.ModularCurves.GeneralField.EmbeddingExtension
import ZilberPink.ModularCurves.GeneralField.FieldTower
import ZilberPink.ModularCurves.GaloisOrbits.ModularRelationTransport
import ZilberPink.ModularCurves.JInvariant.Lemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.C

theorem core_of_count_of_largeOrbitOverField (hcountStatement : CurvePointCount) (hL : LargeOrbitOverField) : CurveCoreBoundOfAbc :=
  core_of_steps C1_holds G0_holds ZilberPinkModularCurves.G.modularRelTransport_holds ZilberPinkModularCurves.J.isCMIffModularRelSelf_holds hcountStatement hL CTower_holds

theorem zilberPinkOverField_of_count_of_largeOrbit (hcountStatement : CurvePointCount) (hL : LargeOrbitOverField) : ZilberPinkGeneralField :=
  zilberPinkOverField_of_core (core_of_count_of_largeOrbitOverField hcountStatement hL)

theorem zilberPink_of_count_of_largeOrbit (hcountStatement : CurvePointCount) (hL : LargeOrbitOverField) : ZilberPinkModularCurves.ZilberPinkModularCurves₂ :=
  zilberPinkOverField_of_count_of_largeOrbit hcountStatement hL

end ZilberPinkModularCurves.C
