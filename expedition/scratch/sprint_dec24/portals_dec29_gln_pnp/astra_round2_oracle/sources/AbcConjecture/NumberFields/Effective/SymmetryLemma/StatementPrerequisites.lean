import AbcConjecture.NumberFields.Effective.SymmetryLemma.Statement
import AbcConjecture.NumberFields.Effective.Representatives.Statement
import AbcConjecture.NumberFields.Effective.IntegerVariables.Statement
import AbcConjecture.NumberFields.Effective.ScaleStructure.Statement

namespace AbcNumberFields.E.Spread
open AbcNumberFields.E.Rep

def ExchangeIndependentOf : Prop := VarTop → SetupLemmas → ExchangeIndependent
def DistEqOfIndep_of : Prop := VarTop → SetupLemmas → DistEqOfIndep
def FarOn_of : Prop := VarTop → SetupLemmas → FarOn
def SymDouble_of : Prop := VarTop → SetupLemmas → RepresentativeLaws → ExchangeIndependent → DistEqOfIndep → FarOn → SymDouble
def SymMono_of : Prop := VarTop → SetupLemmas → SymMono
def SlopeTop_of : Prop := VarTop → SetupLemmas → RepresentativeLaws → SymDouble → SlopeTop
def HatOffIndep_of : Prop := VarTop → SetupLemmas → HatOffIndep
def ShapedSym_of : Prop := VarTop → SetupLemmas → ShapedSym
def ShapedOfTrackingOf : Prop := VarTop → SetupLemmas → RepresentativeLaws → ShapedOfTracking
def ShapedBox_of : Prop := VarTop → SetupLemmas → RepresentativeLaws → ShapedBox
def ShapedSmul_of : Prop := VarTop → SetupLemmas → ShapedSmul
def ShapedNear_of : Prop := VarTop → SetupLemmas → ShapedNear
def ShapedMono_of : Prop := VarTop → SetupLemmas → ShapedMono
def ShapedComp_of : Prop := VarTop → SetupLemmas → ShapedComp

end AbcNumberFields.E.Spread
