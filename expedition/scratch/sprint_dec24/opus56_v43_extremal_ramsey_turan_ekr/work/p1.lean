import ExtremalRamsey.RowSearch
open ExtremalRamsey Graph
example : (allB (2 ^ 8) fun x => decide (1 < countB 8 (bit x)) || small x) = true := by decide +kernel
