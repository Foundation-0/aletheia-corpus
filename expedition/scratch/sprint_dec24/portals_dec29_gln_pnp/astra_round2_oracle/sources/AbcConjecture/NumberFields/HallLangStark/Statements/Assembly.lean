module
public import AbcConjecture.NumberFields.HallLangStark.Statements.SplittingField
public import AbcConjecture.NumberFields.HallLangStark.Statements.BraidInequality

@[expose] public section

noncomputable section

namespace AbcNumberFields.LangStark

open AbcVojtaHyperbolicity AbcNumberFields.UniformBound IsDedekindDomain NumberField Real Module Height

def LangStarkDiscOf : Prop :=
  BraidAffine → SymmetricNorm → QuarticField → TameDiscriminant → FivePointSizes → PathHeight →
    LangStarkDisc

def LangStarkOfDisc : Prop := LangStarkDisc → HallLangStark

end AbcNumberFields.LangStark
