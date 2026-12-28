import ExtremalRamsey.RowSearch
open ExtremalRamsey Graph
example : ((List.range 2000).all fun h => force (h%256) fun m => decide (countB 8 (bit m) ≤ 8)) = true := by decide +kernel
