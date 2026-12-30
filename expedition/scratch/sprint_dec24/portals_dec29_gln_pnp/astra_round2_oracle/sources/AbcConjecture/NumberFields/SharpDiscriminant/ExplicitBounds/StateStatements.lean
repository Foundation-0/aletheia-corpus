module
public import AbcConjecture.NumberFields.SharpDiscriminant.ExplicitBounds.ExponentialTowers
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.GaloisClosureModel

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds
open AbcNumberFields.SharpDiscriminant.Core AbcNumberFields.SharpDiscriminant.StateDescentLemmas

def PrimitiveElementExplicit : Prop := Above leafBound PrimitiveElement
def StateFieldExplicitOf : Prop :=
  ComplexPoint → HouseCalculus → HouseRoot → RootsLift → PrimitiveElementExplicit → Above modelBound FieldStage
def HouseCoordsExplicitOf : Prop :=
  HouseCalculus → ComplexPoint → HouseCoeff → HouseMinpoly → Above leafBound HouseCoords
def FractionCalculusExplicitOf : Prop :=
  SmallCalculus → HouseCalculus → HouseMinpoly → ChainRule → Above leafBound FracCalculus
def ExchangeRelationExplicitOf : Prop :=
  HouseCalculus → ComplexPoint → HouseCoeff → HouseMinpoly → ChainRule → Above leafBound ExchangeRelation
def FrameTreeExplicitOf : Prop := ChainRule → Above leafBound ExchangeRelation → Above modelBound FrameTree
def RepresentationExplicitOf : Prop :=
  SmallCalculus → HouseCalculus → ComplexPoint → HouseRoot → RootsLift → RootLift → HouseCoeff → HouseMinpoly →
    Above leafBound HouseCoords → Above modelBound RepStage
def StateDescentExplicitOf : Prop :=
  SmallCalculus → HouseCalculus → ComplexPoint → HouseRoot → RootsLift → RootLift → HouseCoeff → HouseMinpoly →
    Above shearBound StateDescent
def ModelDataExplicitOf : Prop :=
  Above modelBound FieldStage → GradExists → Above leafBound FracCalculus → ChainRule → Above modelBound RepStage →
    Above modelBound FrameTree → Above dataBound DataStage

end AbcNumberFields.SharpDiscriminant.SharpDiscriminantExplicitBounds
