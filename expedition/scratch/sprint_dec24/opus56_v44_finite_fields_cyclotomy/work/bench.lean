import FiniteFieldsCyclotomy.Checker
open FiniteFieldsCyclotomy
set_option maxRecDepth 100000
def t105 : List (List Int) := [[-1,1],[1,1,1],[1,1,1,1,1],[1,1,1,1,1,1,1],[1,-1,0,1,-1,1,0,-1,1],[1,-1,0,1,-1,0,1,0,-1,1,0,-1,1],
 [1, -1, 0, 0, 0, 1, -1, 1, -1, 0, 1, -1, 1, -1, 1, 0, -1, 1, -1, 1, 0, 0, 0, -1, 1],
 [1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1]]
#eval (check ⟨5,[105],t105⟩).code
#eval (check ⟨1,[2,7],[[1,1,0,0,0,0,0,1]]⟩).code
#eval (check ⟨3,[2,7,127],[[1,1,0,0,0,0,0,1],[0,1],[127]]⟩).code
#eval (check ⟨3,[5,3,124],[[3,3,0,1],[0,1],[2,31]]⟩).code
set_option profiler true
set_option profiler.threshold 5
example : (check ⟨5,[105],t105⟩).code = 0 := by decide +kernel
example : (check ⟨6,[105,7],[-2]::t105⟩).code = 0 := by decide +kernel
example : (check ⟨1,[2,7],[[1,1,0,0,0,0,0,1]]⟩).code = 0 := by decide +kernel
example : (check ⟨3,[2,7,127],[[1,1,0,0,0,0,0,1],[0,1],[127]]⟩).code = 0 := by decide +kernel
example : (check ⟨3,[5,3,124],[[3,3,0,1],[0,1],[2,31]]⟩).code = 0 := by decide +kernel
