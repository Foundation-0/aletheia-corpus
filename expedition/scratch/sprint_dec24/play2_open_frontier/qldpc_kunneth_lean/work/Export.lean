import QldpcKunneth
namespace QldpcKunneth
open Poly Cyc
/-- The exponents present in a ring element. -/
def supp {L : Nat} (x : Cyc L) : List Nat := ((finList L).filter fun i => x i).map (·.val)

/-- The same list for the class of a polynomial, with one remainder computed once. -/
def suppRem (L : Nat) (p : Poly) : List Nat :=
  let q := rem p (modulus L)
  ((finList L).filter fun i => coeff q i.val).map (·.val)
theorem supp_ofPoly (L : Nat) (p : Poly) : supp (ofPoly L p) = suppRem L p := rfl
theorem supp_shift (t : List (List (Option Nat))) (i : Fin 4) (j : Fin 10) :
    supp (shiftMatrix t i j) = suppRem 127 (shiftPoly 127 (entry t i.val j.val)) := rfl

def factorSupp (e : Bool) (i j : Fin 20) : List Nat :=
  let q := if i = j then rem (factorEntry e i.val) (modulus 41) else 0
  ((finList 41).filter fun r => coeff q r.val + (delta (next (n := 19) i) j : Cyc 41) r).map (·.val)
theorem supp_factor (e : Bool) (i j : Fin 20) : supp (factorRing e i j) = factorSupp e i j := by
  have h : factorRing e i j = fun r => coeff (if i = j then rem (factorEntry e i.val) (modulus 41)
      else 0) r.val + (delta (next (n := 19) i) j : Cyc 41) r := by
    show ofPoly 41 (factorEntry e i.val) * delta i j + delta (next (n := 19) i) j = _
    by_cases h : i = j
    · rw [h, delta_self, mul_one, if_pos rfl]; rfl
    · rw [delta_ne h, mul_zero, if_neg h]; rfl
  unfold supp; rw [h]; rfl

#print axioms supp_shift
#print axioms supp_factor
#eval IO.FS.writeFile "../work/export.txt" <| String.join <|
  ([false, true].flatMap fun e => (finList 20).flatMap fun i => (finList 20).map fun j =>
    s!"F{if e then 8 else 6} {i.val} {j.val} {factorSupp e i j}\n") ++
  ((finList 4).flatMap fun i => (finList 10).flatMap fun j =>
    [s!"RX {i.val} {j.val} {suppRem 127 (shiftPoly 127 (entry shiftsX i.val j.val))}\n",
     s!"RZ {i.val} {j.val} {suppRem 127 (shiftPoly 127 (entry shiftsZ i.val j.val))}\n"])
-- the index convention, row 3 and column 5 of circ 7 (t^5): 3 - 5 = 5 mod 7
#eval circ 7 (Poly.X 5) 3 5
end QldpcKunneth
