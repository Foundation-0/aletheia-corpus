import ContextualityWignerMagic
open ContextualityWignerMagic
def t1 (l : List Nat) (j : Nat) : Bool := l.contains j
def t2 (l : List (List Nat)) (j : Nat) : List Nat := l.getD j []
def t3 (i j : Nat) : Bool := (j+1) / 2^i % 2 == 1
def t4 (r c : List Bool) := r.zip c
def t5 (l : List GInt) := l.foldr (· * ·) 1
def t6 (a b : GInt) := a * b
def t7 (P : Pauli) := P.mat
def t8 (n : Nat) (l : List Nat) : Bool := l.any (· == n)
def t9 (l : List (List Nat)) (j : Nat) : List Nat := match l, j with | [], _ => [] | x::_, 0 => x | _::l, j+1 => t9 l j
def t10 {n} (b : Bool) (x : Bits n) : Bits (n+1) | ⟨0,_⟩ => b | ⟨k+1,h⟩ => x ⟨k, Nat.lt_of_succ_lt_succ h⟩
def t11 (n: Nat) : Bool := match n with | 0|3|9 => true | _ => false
def t12 (l : List (Bool × Bool)) (P : List Pauli) := P.zipWith (fun P rc => P.mat rc.1 rc.2) l
def t13 (a b : Int) := a * b
def t14 (a b : Int) := a - b
#print axioms t1
#print axioms t2
#print axioms t3
#print axioms t4
#print axioms t5
#print axioms t6
#print axioms t7
#print axioms t8
#print axioms t9
#print axioms t10
#print axioms t11
#print axioms t12
#print axioms t13
#print axioms t14
theorem x1 : ∀ c : Fin 3, (pmGrid 0 c).commutes (pmGrid 0 0) = true := by decide
#print axioms x1
#print axioms pmGrid
#print axioms PStr.commutes
#print axioms merminValue
#print axioms chi
#print axioms isZero
