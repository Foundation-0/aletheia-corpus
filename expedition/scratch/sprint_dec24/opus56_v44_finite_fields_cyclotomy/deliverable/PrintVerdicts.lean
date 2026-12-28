import FiniteFieldsCyclotomy.ParityData

/-! Prints the verdict code of the Lean checker for every row, one per line. The output is stored as
`lean_verdicts.txt`. -/

open FiniteFieldsCyclotomy in
#eval show IO Unit from allRows.forM fun r => IO.println (check ⟨r.1, r.2.1, r.2.2.1⟩).code
