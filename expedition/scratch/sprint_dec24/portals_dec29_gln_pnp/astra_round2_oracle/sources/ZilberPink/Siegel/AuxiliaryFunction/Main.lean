import ZilberPink.Siegel.AuxiliaryFunction.NoetherStep
import ZilberPink.Siegel.AuxiliaryFunction.Scale.Shear
import ZilberPink.Siegel.AuxiliaryFunction.SiegelLemma
import ZilberPink.Siegel.AuxiliaryFunction.Steps.Part02
import ZilberPink.Siegel.AuxiliaryFunction.Discriminant
import ZilberPink.Siegel.HeightBound.GenericPoint.ScalePreliminaries
import ZilberPink.Siegel.GaloisAction.Part01
import ZilberPink.Siegel.ThetaNullArithmetic.DiscriminantSize

set_option autoImplicit false
namespace SiegelZilberPink.ScaleAuxiliaryFunction.AuxiliaryFunctionMain

theorem h3 : H3 := h3_holds ScalePreliminaries.h0
theorem h4 : H4 := h4_holds ScalePreliminaries.h0 AuxiliaryCoeffBounds.p3
theorem h6 : H6 := SiegelZilberPink.MarkingGaloisAction.h6_of AuxiliaryCoeffBounds.p1 ScalePreliminaries.h0 h3
theorem star : MinpolyConstantTermBound := SiegelZilberPink.MarkingGaloisAction.star_of h3
theorem disc : DiscriminantAsResultant := disc_of h3 h4
theorem shear : ShearLeadingCoefficient := shear_holds AuxiliaryCoeffBounds.p1
theorem sc1 : ScaleShearInduction := ScaleShear.sc1 AuxiliaryCoeffBounds.p1 shear ScalePreliminaries.h0 h4
theorem sc2 : ScaleBaseChange := scaleBaseChange_of_scaleShearInduction AuxiliaryCoeffBounds.p1 shear h3 h6 sc1
theorem ax : AuxiliaryFunctionExists := ax_holds AuxiliaryCoeffBounds.p1 AuxiliaryCoeffBounds.p3 siegel_holds refl_holds ScalePreliminaries.ext h4 h6 ScalePreliminaries.prim disc ScalePreliminaries.aux_existence_result (SiegelZilberPink.ThetaNullArithmetic.dsz AuxiliaryCoeffBounds.p3 h3)

end SiegelZilberPink.ScaleAuxiliaryFunction.AuxiliaryFunctionMain
