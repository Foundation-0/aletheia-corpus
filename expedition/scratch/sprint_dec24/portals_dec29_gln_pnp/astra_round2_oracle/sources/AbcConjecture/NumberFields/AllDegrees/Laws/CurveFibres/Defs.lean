import AbcConjecture.NumberFields.AllDegrees.Laws.CurveStatement
import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight.Graph
import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight.Jets

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan

def shiftMat {R : Type} [CommRing R] (s : R) : Matrix (Fin 2) (Fin 2) R := !![1, s; 0, 1]

def shiftGam {A : Host} {k : ℕ} (E : A.B.IntegerNodeData₂ k) (s : A.O) (e : ℕ) : A.M.Sub (Fin e) :=
  (E.Gam e).map (toField (formMat (shiftMat s) e))

end AbcNumberFields.DegreeFree.Laws.CurveA
