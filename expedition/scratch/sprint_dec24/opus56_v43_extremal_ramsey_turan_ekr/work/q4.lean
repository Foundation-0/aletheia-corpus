import ExtremalRamsey.Schur
open ExtremalRamsey
def goB (c : Nat) : Nat → List Nat → List Nat → Bool
  | _, [], _ => true
  | _, _, [] => true
  | k, a :: l, b :: r => bif Nat.beq a c then (bif Nat.beq b c then false else goB c k l r) else goB c k l r
def mf (prev : List Nat) (c : Nat) : Bool := goB c 0 prev prev.reverse
example : noPath (fun _ => [0,1,2]) mf (fun _ => true) 14 [] = true := by decide +kernel
