import Init

/-!
# Door 25 multiplication laws

The coordinates and orientations here come from the definitions of the
products, independently of every decomposition. Coordinates start at zero.
A vector is read only at the coordinates of its specified dimension.
-/

namespace Door25

abbrev Vec := Nat → Int

def unit (i : Nat) : Vec := fun j => if i = j then 1 else 0

def bar (x : Vec) : Vec := fun i => if i = 0 then x i else -x i

def hamilton (x y : Vec) : Vec
  | 0 => x 0*y 0 - x 1*y 1 - x 2*y 2 - x 3*y 3
  | 1 => x 0*y 1 + x 1*y 0 + x 2*y 3 - x 3*y 2
  | 2 => x 0*y 2 - x 1*y 3 + x 2*y 0 + x 3*y 1
  | 3 => x 0*y 3 + x 1*y 2 - x 2*y 1 + x 3*y 0
  | _ => 0

/-- The last basis element is −kl. -/
def second4 (x : Vec) : Vec := fun i => if i = 3 then -x 7 else x (i+4)

/-- Cayley–Dickson product (ac + t·conj(d)b, da + b·conj(c)).
Hamilton products read only the first four coordinates of their inputs. -/
def doubled (x y : Vec) (t : Int) : Vec := fun i =>
  let b := second4 x
  let d := second4 y
  if i < 4 then hamilton x y i + t * hamilton (bar d) b i
  else
    let z := hamilton d x (i-4) + hamilton b (bar y) (i-4)
    if i = 7 then -z else z

def compact (x y : Vec) : Vec := doubled x y (-1)
def split (x y : Vec) : Vec := doubled x y 1

/-- Contribution of one oriented line. Its three labels are one-based. -/
def line (x y : Vec) (a b c : Nat) : Vec := fun k =>
  let area := fun i j : Nat => x (i-1)*y (j-1) - x (j-1)*y (i-1)
  if k+1 = c then area a b else if k+1 = a then area b c
  else if k+1 = b then area c a else 0

def fano (x y : Vec) : Vec := fun k =>
  line x y 1 2 3 k + line x y 1 4 5 k + line x y 1 6 7 k +
  line x y 2 4 6 k + line x y 2 7 5 k + line x y 3 7 4 k + line x y 3 6 5 k

def dot3 (u v : Vec) : Int := u 0*v 0 + u 1*v 1 + u 2*v 2

def cross3 (u v : Vec) : Vec
  | 0 => u 1*v 2 - u 2*v 1
  | 1 => u 2*v 0 - u 0*v 2
  | 2 => u 0*v 1 - u 1*v 0
  | _ => 0

/-- Zorn order (a,b,u₁,v₁,u₂,v₂,u₃,v₃), with crossed diagonal pairings. -/
def zorn (l r : Vec) : Vec := fun i =>
  let u := fun j : Nat => l (2*j+2)
  let v := fun j : Nat => l (2*j+3)
  let x := fun j : Nat => r (2*j+2)
  let y := fun j : Nat => r (2*j+3)
  match i with
  | 0 => l 0*r 0 + dot3 u y
  | 1 => l 1*r 1 + dot3 v x
  | k+2 =>
    let j := k / 2
    if k % 2 = 0 then l 0*x j + r 1*u j - cross3 v y j
    else r 0*v j + l 1*y j + cross3 u x j

/-- From split Cayley–Dickson to Zorn coordinates. -/
def toZorn (x : Vec) : Vec
  | 0 => x 0 + x 4
  | 1 => x 0 - x 4
  | 2 => x 1 - x 5
  | 3 => -x 1 - x 5
  | 4 => x 2 - x 6
  | 5 => -x 2 - x 6
  | 6 => -x 3 - x 7
  | 7 => x 3 - x 7
  | _ => 0

end Door25
