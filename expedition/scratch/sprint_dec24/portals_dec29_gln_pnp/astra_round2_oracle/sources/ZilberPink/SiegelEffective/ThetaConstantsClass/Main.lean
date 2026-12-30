import ZilberPink.SiegelEffective.RegularZeros.Main
import ZilberPink.SiegelEffective.ThetaConstantsClass.SiegelSet

set_option autoImplicit false

theorem SiegelEffective.thetaConstantsClass_holds : SiegelEffective.ThetaConstantsInClass :=
  SiegelEffective.thetaConstantsClass_of_regularZeroBound SiegelEffective.AV.all.1 SiegelEffective.AV.all.2.1 SiegelEffective.AV.all.2.2.1 SiegelEffective.AV.all.2.2.2.1 SiegelEffective.AV.all.2.2.2.2
