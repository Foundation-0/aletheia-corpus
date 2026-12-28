import Init

namespace Astra

structure Tile (R : Type) where
  a : R
  b : R
  c : R
  d : R

inductive Op where | add | sub | mul
abbrev Gate := Op × Nat × Nat
open Op

-- Wires 0..7 are A then B. Append one wire per instruction.
def program : List Gate := [
  (add,0,2), (sub,0,3), (sub,1,2), (sub,8,3), (sub,11,1),
  (add,4,5), (add,5,6), (add,6,7), (add,4,6), (add,13,15),
  (mul,12,17), (mul,1,4), (mul,10,13), (mul,0,14),
  (mul,11,7), (mul,9,15), (mul,8,17), (mul,12,16),
  (add,19,21), (add,26,22), (sub,20,27), (sub,27,23), (add,28,24),
  (sub,25,28), (sub,31,18), (sub,24,29), (sub,33,25)]

def outputs : Tile Nat := ⟨30,29,32,34⟩

-- At each wire record its kind. 1 is A-linear, 2 B-linear, 3 bilinear.
-- Invalid operands or references reject the certificate.
def inspect : List Gate → List Nat → Nat → Nat → Option (Nat × Nat)
  | [], tags, m, s =>
    if [outputs.a,outputs.b,outputs.c,outputs.d].all (fun i => tags.getD i 0 == 3)
    then some (m,s) else none
  | (op,i,j)::rest, tags, m, s =>
    let x := tags.getD i 0
    let y := tags.getD j 0
    match op with
    | mul => if x == 1 && y == 2 then inspect rest (tags ++ [3]) (m+1) s else none
    | _ => if x != 0 && x == y then inspect rest (tags ++ [x]) m (s+1) else none

theorem bilinear_cost :
    inspect program [1,1,1,1,2,2,2,2] 0 0 = some (8,19) := by decide

section
variable {R : Type} [Lean.Grind.CommRing R]

def step (v : List R) (g : Gate) : List R :=
  let x := v.getD g.2.1 0
  let y := v.getD g.2.2 0
  v ++ [match g.1 with | add => x+y | sub => x-y | mul => x*y]

def run (A B : Tile R) : Tile R :=
  let v := program.foldl step [A.a,A.b,A.c,A.d,B.a,B.b,B.c,B.d]
  ⟨v.getD outputs.a 0, v.getD outputs.b 0, v.getD outputs.c 0, v.getD outputs.d 0⟩

def direct (x y : Tile R) : Tile R :=
  ⟨x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d,
   x.a*y.b+x.b*y.a+x.c*y.d+x.d*y.c,
   x.a*y.c+x.b*y.d+x.c*y.a+x.d*y.b,
   x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩

def fast (x y : Tile R) : Tile R :=
  let ac := x.a+x.c
  let ad := x.a-x.d
  let bc := x.b-x.c
  let acd := ac-x.d
  let alt := acd-x.b
  let ef := y.a+y.b
  let fg := y.b+y.c
  let gh := y.c+y.d
  let eg := y.a+y.c
  let all := ef+gh
  let s := x.b*y.a + x.a*fg + acd*y.d
  let t := bc*ef-s
  let u := s-ad*gh
  let v := ac*all
  let w := alt*eg
  ⟨t+v, u, w-t-alt*all, v-u-w⟩

set_option maxRecDepth 4096 in
theorem decode (A B : Tile R) : run A B = fast A B := by rfl

theorem tile_identity (A B : Tile R) : run A B = direct A B := by
  rw [decode]
  unfold fast direct
  dsimp only
  congr 1 <;> grind

def walsh (x : Tile R) : Tile R :=
  ⟨x.a+x.b+(x.c+x.d), x.a-x.b+(x.c-x.d),
   x.a+x.b-(x.c+x.d), x.a-x.b-(x.c-x.d)⟩

def pointwise (x y : Tile R) : Tile R :=
  ⟨x.a*y.a,x.b*y.b,x.c*y.c,x.d*y.d⟩

theorem walsh_fusion (A B : Tile R) :
    walsh (run A B) = pointwise (walsh A) (walsh B) := by
  rw [tile_identity]
  unfold direct pointwise walsh
  dsimp only
  congr 1 <;> grind
end

theorem integers (A B : Tile Int) : run A B = direct A B := tile_identity A B

-- q = squared first coordinate, r = remaining squared mass. In a midrise
-- 4-bit block q <= 225, r >= d-1. Cross multiplication avoids square roots.
theorem axis_bound (q r d : Nat) (hq : q ≤ 225) (hr : d ≤ r+1) :
    (224+d)*q ≤ 225*(q+r) := by
  have h := Nat.mul_le_mul_right q hr
  have h' := Nat.mul_le_mul_left r hq
  rw [Nat.add_mul, Nat.one_mul] at h
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm r 225] at *
  omega

-- For d=16 every such word has axis cosine < 969/1000, so the
-- squared chord at that axis exceeds 31/500, also after any fixed rotation.
theorem lut16_axis (q r : Nat) (hq : q ≤ 225) (hr : 15 ≤ r) :
    1000^2*q < 969^2*(q+r) := by
  have h := axis_bound q r 16 hq (by omega)
  simp only [Nat.mul_add, Nat.add_mul] at *
  omega

#print axioms bilinear_cost
#print axioms decode
#print axioms tile_identity
#print axioms walsh_fusion
#print axioms integers
#print axioms axis_bound
#print axioms lut16_axis
end Astra
