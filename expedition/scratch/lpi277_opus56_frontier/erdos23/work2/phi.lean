
def at2 (m : List (List Int)) (i j : Nat) : Int := (m.getD i []).getD j 0
def col (g : List (List Nat)) (i j : Nat) : Nat := (g.getD i []).getD j 0

/-- Contribution `49 * 8 * cost - 8` of the rooted cuts; states 0, 1, 2 mean side
probabilities 0, 1/2, 1. -/
def cutRow (e : Bool) (i j : Nat) : List (Int × List Int) → Int
  | [] => 0
  | (w, s) :: r =>
    (if e then 49 * w * (s.getD i 0 * s.getD j 0 + (2 - s.getD i 0) * (2 - s.getD j 0)) else 0)
      - 8 * w + cutRow e i j r

def rootTerm (g : List (List Nat)) (a b c x y : Nat) : Int :=
  match root (col g a b + 3 * col g a c + 9 * col g b c) with
  | none => 0
  | some R =>
    let i := R.idx.getD (col g x a + 3 * col g x b + 9 * col g x c) 99
    let j := R.idx.getD (col g y a + 3 * col g y b + 9 * col g y c) 99
    cutRow (col g x y == 1) i j R.cuts + at2 R.mat i j

def flag1 (g : List (List Nat)) (r a b : Nat) : Nat :=
  let u := col g r a
  let v := col g r b
  oneIdx.getD (min u v + 3 * max u v + 9 * col g a b) 99

def permTerm (g : List (List Nat)) : List Nat → Int
  | [a, b, c, x, y] => rootTerm g a b c x y + at2 POne (flag1 g a b c) (flag1 g a x y)
  | _ => 0

/-- Combined certificate row, summed over all orderings of the five sampled points. -/
def phi (g : List (List Nat)) : Int := perms.foldr (fun p s => permTerm g p + s) 0

