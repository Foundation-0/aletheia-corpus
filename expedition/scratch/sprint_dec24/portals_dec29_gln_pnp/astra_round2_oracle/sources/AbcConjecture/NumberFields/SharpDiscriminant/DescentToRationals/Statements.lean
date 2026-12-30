module
public import AbcConjecture.NumberFields.SharpDiscriminant.DescentToRationals.Assembly
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.Implications

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Loc

def CertificateOfSymmetricFunctions : Prop := SymEx → Cert

def SplitPointIdentityOf : Prop :=
  AbcNumberFields.V.Cover.SpanLaws → AbcNumberFields.V.Cover.RootJets → AbcNumberFields.V.Cover.ClearInverse → Lagrange → TraceBound → SplitPointIdentity

def IdemLocOf : Prop := Interpolation → IdemLoc

def SepLocOf : Prop := Interpolation → Avoid → MovesMod → Ladder → Descend → DescendUnit → SepLoc

def ApproxPrimesOf : Prop := CoeffLower → CoeffUpper → ApproxPrimes

def FinitePlaceRationalChoiceOf : Prop :=
  RatOrder → Interpolation → CoeffLower → CoeffUpper → Ladder → SepLoc → IdemLoc → ApproxPrimes → FinitePlaceRationalChoice

def ComplexPlaceRationalChoiceOf : Prop := Interpolation → ApproxReal → ComplexPlaceRationalChoice

def SizesOf : Prop := IntVal → NormBd → IntegralOrder → Sizes

def PrimeClsOf : Prop := SplitPointIdentity → AbcNumberFields.V.Cover.WittRoots → PrimeCls

def PointFinOf : Prop := Sizes → FinitePlaceRationalChoice → LogSum → RatOrder → PointFin

def PointInfOf : Prop := Sizes → ComplexPlaceRationalChoice → PointInf

def AlgebraProductFormulaDescent : Prop := Cert → PrimeCls → PointFin → PointInf → GenPt → SlowSpec → AbcNumberFields.SharpDiscriminant.Core.AlgebraProductFormulaOf

end AbcNumberFields.SharpDiscriminant.Loc
