import ExtremalRamsey.RowSearch
open ExtremalRamsey Graph
example : ((List.range 2000).all fun h => force (h%256) fun m => [77,78].all fun r => small (Nat.land (Nat.land m 0) r)) = true := by decide +kernel
