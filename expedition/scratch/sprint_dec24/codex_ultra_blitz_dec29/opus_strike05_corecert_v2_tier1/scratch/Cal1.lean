import Init
set_option autoImplicit false
open Std Lean.Grind

namespace PolyCert
abbrev P1 := List Int
abbrev P2 := List P1

def add1 : P1 → P1 → P1
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add1 p q
def smul1 (c : Int) : P1 → P1
  | [] => []
  | a :: p => (c * a) :: smul1 c p
def mul1 : P1 → P1 → P1
  | [], _ => []
  | a :: p, q => add1 (smul1 a q) (0 :: mul1 p q)
def add2 : P2 → P2 → P2
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => add1 a b :: add2 p q
def neg2 : P2 → P2
  | [] => []
  | a :: p => smul1 (-1) a :: neg2 p
def cmul2 (a : P1) : P2 → P2
  | [] => []
  | b :: q => mul1 a b :: cmul2 a q
def mul2 : P2 → P2 → P2
  | [], _ => []
  | a :: p, q => add2 (cmul2 a q) ([] :: mul2 p q)
def pow2 (p : P2) : Nat → P2
  | 0 => [[1]]
  | n + 1 => mul2 (pow2 p n) p

inductive E where
  | c : Int → E
  | x : E
  | y : E
  | add : E → E → E
  | sub : E → E → E
  | mul : E → E → E
  | pow : E → Nat → E

def E.toP : E → P2
  | .c n => [[n]]
  | .x => [[], [1]]
  | .y => [[0, 1]]
  | .add a b => add2 a.toP b.toP
  | .sub a b => add2 a.toP (neg2 b.toP)
  | .mul a b => mul2 a.toP b.toP
  | .pow a n => pow2 a.toP n


open E in
def bigE : E := mul (mul (pow (add x (c 2)) 16) (pow (add y (c 1)) 10)) (mul (pow (add x (c 3)) 16) (pow (add y (c 5)) 10))
def nn1 : P1 → Bool
  | [] => true
  | a :: p => decide (0 ≤ a) && nn1 p
def nn2 : P2 → Bool
  | [] => true
  | a :: p => nn1 a && nn2 p
theorem cal : nn2 bigE.toP = true := by decide +kernel
end PolyCert
