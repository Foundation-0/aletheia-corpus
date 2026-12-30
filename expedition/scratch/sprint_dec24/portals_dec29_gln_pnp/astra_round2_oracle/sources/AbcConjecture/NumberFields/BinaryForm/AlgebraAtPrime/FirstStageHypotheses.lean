module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.FirstStageStatement

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

def OneCopyFirstOf : Prop := InverseTower → WittDegree → RootExpansion → LowDiv → LowSumDegree → BarDivDegree →
  ProductDiv → PartialFractions → OneCopyFirst

def FirstStageOf : Prop := InverseTower → WittDegree → RootExpansion → LowDiv → LowSumDegree → BarDivDegree →
  ProductDiv → PartialFractions → FirstStage

end AbcNumberFields.BinaryForm.AlgebraAtPrime
