import CombinatorialGames.ParityData

/-! Prints the verdict code of every row, one per line. The output is `lean_verdicts.txt`. -/

open CombinatorialGames in
#eval show IO Unit from allRows.forM fun r => IO.println (rowCode r)
