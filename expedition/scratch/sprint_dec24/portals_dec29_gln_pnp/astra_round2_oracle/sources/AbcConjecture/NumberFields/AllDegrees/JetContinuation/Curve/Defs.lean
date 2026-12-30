import AbcConjecture.NumberFields.AllDegrees.ContinuedJets

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def pairWeight {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  (if x.2 = j then 1 else 0) + if (x.2 : ℕ) + 1 = j then 1 else 0

def planeShear {A : Type} (t : Witt p) (w : Matrix Bool A (Witt p)) : Matrix Bool A (Witt p) :=
  shearRows (fun _ : Unit => false) (fun _ => true) t w

end AbcNumberFields.DegreeFree.Continued.Curve
