module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Torus.Statement

@[expose] public section

namespace AbcNumberFields.ThetaHeights

theorem thetaImmersion_of_stages (h : ThetaMapImmersion) (hO : ThetaImmersionOf) :
    ThetaImmersion :=
  hO h

theorem thetaImageClosed_of_stages (h : ThetaImageCutOut) (hO : ThetaImageClosedOf) :
    ThetaImageClosed :=
  hO h

theorem thetaImmersion_of_even_stages (h : ThetaMapImmersionEven) (hO : ThetaImmersionOfEven) :
    ThetaImmersion :=
  hO h

end AbcNumberFields.ThetaHeights
