import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.CurveExistence
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.FibreFinite
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.HeightAsSum
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.ZeroObjectDegree
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.TelescopeStep
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.TaylorImage
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.GraphDegree
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.PreimageDegree
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.DirectSumDegree
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.SectionModuleLowerBound
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.FibreHeight
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.ReducedData
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.ReducedSectionLength
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.ReducedFibreDistance
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.StrongFibre
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.GoodReduction
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.VolumeBound
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.SectionDegree
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.SublatticeSaturation
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.TorsionComposite
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.TorsionScalar
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.TorsionSplitInjection
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.TorsionCongruence
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.TrivialDegrees
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.VolumeComposite
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.VolumeLeftInverse
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.VolumeProjection
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.VolumeScaledInclusion
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.VolumeCongruence

namespace AbcNumberFields.DegreeFree.Laws.CurveA

theorem volumeBoundLaw : VolumeBound :=
  volumeBound (Volume.volMul (Volume.tauAtMul Volume.barBasics)) (Volume.volImg Volume.degBotTop)
    (Volume.volProj Volume.degBotTop)
    (Volume.volSmulIncl (Volume.tauAtSmul Volume.barBasics) (Volume.tauAtSplit Volume.barBasics) Volume.degBotTop)
    (Volume.volCongr (Volume.tauAtCongr Volume.barBasics))

theorem gamLowerLaw : GamLower := gamLower (degComap volumeBoundLaw degGraph) degLam

theorem sectionDegreeLaw : CurveB.SectionDegree := CurveB.sectionDegree gamLowerLaw

theorem curveExistsLaw : CurveExists := curveExists

theorem curveHeightLaw : CurveHeight :=
  curveHeight fiberObject heightEqSum degFinZero telescopeStep taylorImage gamLowerLaw

theorem curveReductionLaw : CurveReduction :=
  curveReduction redDataExists redGamLength redFiberDist strongFiberEq gamLowerLaw

end AbcNumberFields.DegreeFree.Laws.CurveA
