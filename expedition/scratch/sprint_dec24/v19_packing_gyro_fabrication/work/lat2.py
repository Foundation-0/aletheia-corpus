p='PackingGyroFab/Lattice.lean'
s=open(p).read()
s=s.replace("(h : Shortest G m S) (hS : S ≠ []) (r : Rat)\n","(h : Shortest G m S) (r : Rat)\n")
s=s.replace("exact sum_congr fun k => by split <;> grind","exact sum_congr fun k => by rcases Classical.em (k = i) with h | h <;> simp [h]")
s=s.replace("Int.lt_or_ge m","Int.lt_or_le m")
i=s.rindex("end PackingGyroFab")
s=s[:i]+'''/-! ## The lattices of the plane, of space and of dimension four -/

/-- The bounds for a lattice whose form is given by squares per coordinate, written as lists. -/
def mkBounds (n radius : Nat) (weight : List Rat) (squares : List (List (Rat × List Rat))) : Bounds n where
  weight i := weight.getD i 0
  squares i := (squares.getD i []).map fun s => ⟨s.1, fun j => s.2.getD j 0⟩
  radius := radius

def mkGram (n : Nat) (rows : List (List Int)) : Gram n := fun i j => (rows.getD i []).getD j 0

/-- Square lattice. -/
def z2 : Gram 2 := mkGram 2 [[1, 0], [0, 1]]
/-- Hexagonal lattice, scaled to shortest squared length 2. -/
def a2 : Gram 2 := mkGram 2 [[2, 1], [1, 2]]
/-- Cubic lattice. -/
def z3 : Gram 3 := mkGram 3 [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
/-- Face-centred cubic lattice: the basis `(1,1,0), (1,0,1), (0,1,1)`. -/
def fcc : Gram 3 := mkGram 3 [[2, 1, 1], [1, 2, 1], [1, 1, 2]]
/-- Body-centred cubic lattice: the basis `(-1,1,1), (1,-1,1), (1,1,-1)`. -/
def bcc : Gram 3 := mkGram 3 [[3, -1, -1], [-1, 3, -1], [-1, -1, 3]]
/-- Hexagonal layers stacked exactly above each other, scaled to shortest squared length 2. -/
def prism : Gram 3 := mkGram 3 [[2, 1, 0], [1, 2, 0], [0, 0, 2]]
/-- A face-centred lattice pulled slightly apart: only six vectors keep the shortest length. -/
def loose : Gram 3 := mkGram 3 [[20, 9, 9], [9, 20, 9], [9, 9, 20]]
def z4 : Gram 4 := mkGram 4 [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
/-- `D4`: the basis `(1,-1,0,0), (0,1,-1,0), (0,0,1,-1), (0,0,1,1)`. -/
def d4 : Gram 4 := mkGram 4 [[2, -1, 0, 0], [-1, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 2]]

'''+s[i:]
open(p,'w').write(s)
