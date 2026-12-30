import AbcConjecture.NumberFields.Effective.SymmetryLemma.StatementPrerequisites

namespace AbcNumberFields.E.Spread
open AbcNumberFields.E.Rep

theorem spreadLaws_of_parts (hV : VarTop) (hW : SetupLemmas) (hR : RepresentativeLaws)
    (hExchangeIndependent : ExchangeIndependentOf)
    (hDistEqOfIndep : DistEqOfIndep_of)
    (hFarOn : FarOn_of)
    (hSymDouble : SymDouble_of)
    (hSymMono : SymMono_of)
    (hSlopeTop : SlopeTop_of)
    (hHatOffIndep : HatOffIndep_of)
    (hShapedSym : ShapedSym_of)
    (hShapedOfTracking : ShapedOfTrackingOf)
    (hShapedBox : ShapedBox_of)
    (hShapedSmul : ShapedSmul_of)
    (hShapedNear : ShapedNear_of)
    (hShapedMono : ShapedMono_of)
    (hShapedComp : ShapedComp_of) : SpreadLaws := by
  have eExchIndep : ExchangeIndependent := hExchangeIndependent hV hW
  have eDistEqOfIndep : DistEqOfIndep := hDistEqOfIndep hV hW
  have eFarOn : FarOn := hFarOn hV hW
  have eSymDouble : SymDouble := hSymDouble hV hW hR eExchIndep eDistEqOfIndep eFarOn
  have eSymMono : SymMono := hSymMono hV hW
  have eSlopeTop : SlopeTop := hSlopeTop hV hW hR eSymDouble
  have eHatOffIndep : HatOffIndep := hHatOffIndep hV hW
  have eShapedSym : ShapedSym := hShapedSym hV hW
  have eShapedOfTrk : ShapedOfTracking := hShapedOfTracking hV hW hR
  have eShapedBox : ShapedBox := hShapedBox hV hW hR
  have eShapedSmul : ShapedSmul := hShapedSmul hV hW
  have eShapedNear : ShapedNear := hShapedNear hV hW
  have eShapedMono : ShapedMono := hShapedMono hV hW
  have eShapedComp : ShapedComp := hShapedComp hV hW
  exact ⟨eExchIndep, eDistEqOfIndep, eFarOn, eSymDouble, eSlopeTop, eSymMono, eHatOffIndep, eShapedSym, eShapedOfTrk,
    eShapedBox, eShapedSmul, eShapedNear, eShapedMono, eShapedComp⟩

end AbcNumberFields.E.Spread
