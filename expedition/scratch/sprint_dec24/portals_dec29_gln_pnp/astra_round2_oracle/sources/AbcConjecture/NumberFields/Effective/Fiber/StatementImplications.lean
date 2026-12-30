import AbcConjecture.NumberFields.Effective.Fiber.Statement
import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites

namespace AbcNumberFields.E.Fiber
open AbcNumberFields.E.Rep

def ExistsDatumOfLaw_of : Prop := VarTop → SetupLemmas → RepresentativeLaws → ExistsDatumOfLaw
def TotalVariationShearOfFreshOf : Prop := VarTop → SetupLemmas → RepresentativeLaws → TotalVariationShearOfFresh
def ExistsDatum_of : Prop := VarTop → SetupLemmas → RepresentativeLaws → ExistsDatum
def OffNodesOfAdmissibleOf : Prop := VarTop → SetupLemmas → RepresentativeLaws → OffNodesOfAdmissible
def MassSub_of : Prop := VarTop → SetupLemmas → RepresentativeLaws → MassSub
def FibFin_of : Prop := VarTop → SetupLemmas → RepresentativeLaws → OffNodesOfAdmissible → FibFin
def NrmFibEq_of : Prop := VarTop → SetupLemmas → RepresentativeLaws → OffNodesOfAdmissible → NrmFibEq
def StepFib_of : Prop := VarTop → SetupLemmas → RepresentativeLaws → OffNodesOfAdmissible → FibFin → NrmFibEq → StepFib
def CurveAt_of : Prop := VarTop → SetupLemmas → RepresentativeLaws → CurveAt
def RedFib_of : Prop := VarTop → SetupLemmas → RepresentativeLaws → OffNodesOfAdmissible → FibFin → RedFib
def FibRep_of : Prop := VarTop → SetupLemmas → RepresentativeLaws → OffNodesOfAdmissible → FibFin → NrmFibEq → MassSub → CurveAt → RedFib → FibRep
def NumFib_of : Prop := VarTop → SetupLemmas → RepresentativeLaws → FibreClassLaws → NumFib
def NumFibFromLemmas : Prop := VarTop → SetupLemmas → RepresentativeLaws → FiberLemmas → NumFib

end AbcNumberFields.E.Fiber
