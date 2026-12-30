module
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.ProductFormulas
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.AuxiliaryPolynomial
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.LatticeTransference
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.RationalSystems

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Core


def AlgebraProductFormulaOf : Prop := JetProductFormulaOverRat → AlgebraProductFormula

def FrameInequalityOf : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], AbcNumberFields.SharpDiscriminant.Aux.Auxiliary p K) → AlgebraProductFormula → FrameInequality

def SharpOf : Prop := FrameInequality → AbcVojtaHyperbolicity.UniformSharp

end AbcNumberFields.SharpDiscriminant.Core
