import AbcConjecture.NumberFields.HeightInequalities.CurveHeights.Defs

namespace AbcNumberFields.Extra.CurveHeights

def BalancedDenominatorOfElement : Prop := DegreeFree.BalancedDenominatorOf

def IntegralModelOfDenominator : Prop := DegreeFree.BalancedDenominator → DegreeFree.CurveModel curveModelConst

def IntegralPointBound : Prop := DegreeFree.CurvePoint curvePointConst

def RankMinorBound : Prop := DegreeFree.RankMinor

def IrreducibleOfRank : Prop := DegreeFree.RankMinor → DegreeFree.IrreducibleSurvives irreducibleConst

def DivisorBoundOfRank : Prop := DegreeFree.RankMinor → DegreeFree.DivisorBoundSurvives divisorConst

def DataOfParts : Prop := DegreeFree.DataSurviveOf

def PointBound : Prop := DegreeFree.PointSurvives positionConst

end AbcNumberFields.Extra.CurveHeights
