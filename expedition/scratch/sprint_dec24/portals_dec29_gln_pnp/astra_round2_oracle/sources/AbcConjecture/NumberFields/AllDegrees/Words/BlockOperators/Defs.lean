import AbcConjecture.NumberFields.AllDegrees.WittPointCorrespondence
import AbcConjecture.Foundations.WittJets.LengthDimension.JointProduct
import AbcConjecture.Foundations.WittJets.LengthDimension.BlockProducts.BlockOperators

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointBlockOperators
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcNumberFields.DegreeFree

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ}

def contCone (ξ : CombOver W n) (E : G.BlockVariableName dep → NameSampleSpace → ZMod (p ^ n)) (y : ι → Witt p)
    (T : Finset (WittPolynomials.Var dep)) : W.M.F :=
  ξ E (Matrix.of (G.fr dep y fun α => Pi.single α 1)) (G.wt dep (chi T) 0)

end AbcNumberFields.DegreeFree.Words.WittPointBlockOperators
