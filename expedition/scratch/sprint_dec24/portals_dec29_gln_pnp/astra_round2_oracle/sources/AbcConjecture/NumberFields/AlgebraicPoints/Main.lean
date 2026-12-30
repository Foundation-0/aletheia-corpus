import AbcConjecture.NumberFields.AlgebraicPoints.Assembly
import AbcConjecture.NumberFields.HeightInequalities.Points.WitnessTraces.Main
import AbcConjecture.NumberFields.AlgebraicPoints.SheetAtPoint
import AbcConjecture.NumberFields.HeightInequalities.Points.NormalFields.Main
import AbcConjecture.NumberFields.AlgebraicPoints.LocusDimensionDrop
import AbcConjecture.NumberFields.AlgebraicPoints.IsolatedPointHeight
import AbcConjecture.NumberFields.AlgebraicPoints.InitialLocus
import AbcConjecture.NumberFields.AlgebraicPoints.DescentStep
import AbcConjecture.NumberFields.AlgebraicPoints.SubvarietyDescent
import AbcConjecture.NumberFields.AlgebraicPoints.FrameDeterminantBound
import AbcConjecture.NumberFields.AlgebraicPoints.IntoTorus
import AbcConjecture.NumberFields.AlgebraicPoints.FrameInequality
import AbcConjecture.NumberFields.AlgebraicPoints.QuotientFrameInequality
import AbcConjecture.NumberFields.AlgebraicPoints.GradientHeight
import AbcConjecture.NumberFields.AlgebraicPoints.Hypersurfaces
import AbcConjecture.NumberFields.AlgebraicPoints.FunctionFieldFrames
import AbcConjecture.NumberFields.AlgebraicPoints.VojtaDualInequality
import AbcConjecture.NumberFields.AlgebraicPoints.ManyTermInequality

namespace AbcNumberFields.Points

theorem framesTower : FramesTower :=
  framesTower_of
    ⟨traceWitnessOf, sheetAtPointOf, normalFieldsOf, nextLocusOf, isolatedHeightOf, initialLocus, descentStepOf,
      torusViolatorOf, gainOfFramesOf, intoTorus, framesOf⟩

theorem allPointsTower : AllPointsTower :=
  allPointsTower_of
    ⟨quotFramesOf, gradientBoundOf, hypersurfaceOf, fieldFramesOf, vojtaDualOf, termsOf⟩ framesTower

end AbcNumberFields.Points
