import CodingHomology.Pascal
/-
Faults that a checker can report.
-/
namespace CodingHomology

/-- Faults a checker can report. -/
inductive Tag where
  | dimensionMismatch | lighterWord | notAWord | zeroWord | weightMismatch
  | notOrthogonal | rankMismatch | notIndependent | weightsMismatch | dualWeightsMismatch
  | syndromeMismatch | lighterError | syndromesCollide | spaceLeft
  | tooClose | boundNotApplicable | notTight | boundAllows | distanceZero | uncovered
  | notComplex | homologyMismatch | lighterCycle | lighterCocycle
  | notCycle | trivialCycle | cycleWeight | notCocycle | trivialCocycle | cocycleWeight
  | fillingMismatch | notGenerating | indexRange | rowsCommute | productXMismatch | productZMismatch
  | notFourCycle | sharedPlaces | degreeTooSmall | tooManyErrors | notStalled
  | notUniform | notPlane | matroidsDiffer | notIncreasing | determinantMismatch | smallDeterminant
  deriving DecidableEq, Repr

/-- Report `t` unless `b` holds. -/
def need (b : Bool) (t : Tag) : List Tag := if b then [] else [t]

theorem need_nil {b : Bool} {t : Tag} : need b t = [] ↔ b = true := by cases b <;> simp [need]

theorem need_cons {b : Bool} {t : Tag} {l : List Tag} : need b t ++ l = [] ↔ b = true ∧ l = [] := by
  rw [List.append_eq_nil_iff, need_nil]

theorem getD_lt {α : Type} {l : List α} {i : Nat} (d : α) (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

end CodingHomology
