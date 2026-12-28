import ExtremalRamsey.Schur
open ExtremalRamsey
example : avoids 17 (circ 17 [1, 2, 4, 8, 9, 13, 15, 16]) 4 4 = true := by decide +kernel
