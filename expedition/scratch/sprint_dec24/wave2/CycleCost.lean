import PsdCorrCompletion

open PsdCorrCompletion

/-- A rational feasible point below the cost of the rank three example.
Run in the correlation completion project with its library built. -/
def witness : Mat 5 :=
  let r : Rat := 101/125
  let s : Rat := 309/1000
  mat [[1, r, s, -s, -r], [r, 1, r, s, -s], [s, r, 1, r, s],
       [-s, s, r, 1, r], [-r, -s, s, r, 1]]

theorem feasible_below_half :
    IsCompletion c5Mask (c5Partial (101/125)) witness ∧
    (5 - witness 0 1 - witness 1 2 - witness 2 3 - witness 3 4 + witness 0 4) / 2 = 12/25 ∧
    (12/25 : Rat) < 1/2 := by
  refine ⟨⟨by decide +kernel, by decide +kernel, ?_⟩, by decide +kernel, by decide +kernel⟩
  unfold Agrees
  decide +kernel

#print axioms feasible_below_half
