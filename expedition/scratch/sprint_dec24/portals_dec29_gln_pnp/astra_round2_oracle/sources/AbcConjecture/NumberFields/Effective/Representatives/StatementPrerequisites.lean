import AbcConjecture.NumberFields.Effective.Representatives.Statement
import AbcConjecture.NumberFields.Effective.IntegerVariables.Statement
import AbcConjecture.NumberFields.Effective.ScaleStructure.Statement

namespace AbcNumberFields.E.Rep

def FamilyOfConfigurationOf : Prop := VarTop → SetupLemmas → FamilyOfConfiguration
def FamilyShearOf : Prop := VarTop → SetupLemmas → FamilyShear
def FamLin_of : Prop := VarTop → SetupLemmas → FamLin
def Transfer_of : Prop := VarTop → SetupLemmas → Transfer
def ZetaNear_of : Prop := VarTop → SetupLemmas → ZetaNear
def DistZeta_of : Prop := VarTop → SetupLemmas → DistZeta
def GramDistanceLeOf : Prop := VarTop → SetupLemmas → GramDistanceLe
def ZetaEquivariantOf : Prop := VarTop → SetupLemmas → ZetaEquivariant
def KOne_of : Prop := VarTop → SetupLemmas → ZetaNear → ZetaEquivariant → KOne
def ExistsK_of : Prop := VarTop → SetupLemmas → Transfer → ZetaNear → ZetaEquivariant → KOne → ExistsK
def TrackingMonoOf : Prop := VarTop → SetupLemmas → TrackingMono
def TrackingCentredOf : Prop := VarTop → SetupLemmas → TrackingCentred
def TrackingMoveAllOf : Prop := VarTop → SetupLemmas → TrackingMoveAll
def TrackingMoveOf : Prop := VarTop → SetupLemmas → TrackingMoveAll → TrackingMove
def TrackingOffProbabilityOf : Prop := VarTop → SetupLemmas → TrackingOffProbability
def TrackingNearOf : Prop := VarTop → SetupLemmas → TrackingNear
def TrackingCongrOf : Prop := VarTop → SetupLemmas → TrackingCongr
def TrackingPullbackOf : Prop := VarTop → SetupLemmas → TrackingPullback
def TrackingBoxOf : Prop := VarTop → SetupLemmas → Transfer → TrackingBox
def TrackingExistsPrimeOf : Prop := VarTop → SetupLemmas → Transfer → TrackingExistsPrime
def RepresentativeCentredOf : Prop := VarTop → SetupLemmas → TrackingCentred → RepresentativeCentred
def RepExt_of : Prop := VarTop → SetupLemmas → RepExt
def RepresentativeShearOf : Prop := VarTop → SetupLemmas → RepresentativeShear
def RepUnit_of : Prop := VarTop → SetupLemmas → RepUnit
def RepBox_of : Prop := VarTop → SetupLemmas → TrackingBox → RepBox
def RepSmul_of : Prop := VarTop → SetupLemmas → RepSmul
def RepresentativeDistInnerOf : Prop := VarTop → SetupLemmas → Transfer → DistZeta → TrackingExistsPrime → RepresentativeDistInner
def RepNrmMean_of : Prop := VarTop → SetupLemmas → DistZeta → RepNrmMean
def RepExact_of : Prop := VarTop → SetupLemmas → RepExact
def TrackingMapOf : Prop := VarTop → SetupLemmas → TrackingMap
def RepresentativeInnerCentredOf : Prop := VarTop → SetupLemmas → RepresentativeDistInner → RepNrmMean → RepresentativeInnerCentred
def LowMv_of : Prop := VarTop → SetupLemmas → LowMv
def LowSmul_of : Prop := VarTop → SetupLemmas → LowSmul
def NumFam_of : Prop := VarTop → SetupLemmas → RepresentativeLaws → NumFam
def NumExistsK_of : Prop := VarTop → SetupLemmas → RepresentativeLaws → NumExistsK

end AbcNumberFields.E.Rep
