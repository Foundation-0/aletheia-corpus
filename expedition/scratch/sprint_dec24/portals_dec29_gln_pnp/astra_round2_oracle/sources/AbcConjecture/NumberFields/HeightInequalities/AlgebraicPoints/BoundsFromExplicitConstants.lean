import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.StagesAlgebra
import AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.PolynomialModels

noncomputable section
namespace AbcNumberFields.Extra.AllPoints
open AbcNumberFields.DegreeFree.Vojta

def ShortMultiplesBound : Prop := ShortMultiplesWithOf → VojtaExplicitBounds.ShortMultiplesWithOf

def StagesAlgebraBound : Prop := StagesAlgebraExplicitOf → VojtaExplicitBounds.StagesAlgebraWithOf

def MergeBound : Prop := MergeWithOf → VojtaExplicitBounds.MergeWithOf

end AbcNumberFields.Extra.AllPoints
