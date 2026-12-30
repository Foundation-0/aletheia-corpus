import Door29.Square
import Door29.Dimension
import Door29.Clifford

/-! # Conversion of three-by-three block arithmetic to ordinary matrix arithmetic -/

namespace Door25.Lower

open Lean.Grind Semiring CommSemiring Ring
open Door25.LA

variable {K : Type} [Field K] {n m : Nat}

abbrev three (n : Nat) := n+n+n
def ix (i : Fin n) := (i.castAdd n).castAdd n
def iy (i : Fin n) := (i.natAdd n).castAdd n
def iz (i : Fin n) := i.natAdd (n+n)

theorem three_cases {P : Fin (three n) → Prop}
    (x : ∀ i, P (ix i)) (y : ∀ i, P (iy i)) (z : ∀ i, P (iz i)) :
    ∀ i, P i :=
  Fin.addCases (motive := P)
    (Fin.addCases (motive := fun i => P (i.castAdd n)) x y) z

def flat (A : Blocks (Sq K n)) : Mat K (three n) (three n) :=
  concatRows (concatRows
    (concatCols (concatCols A.xx.val A.xy.val) A.xz.val)
    (concatCols (concatCols A.yx.val A.yy.val) A.yz.val))
    (concatCols (concatCols A.zx.val A.zy.val) A.zz.val)

theorem sum_three (f : Fin (three n) → K) :
    fsum f = fsum (fun i => f (ix i)) + fsum (fun i => f (iy i)) +
      fsum (fun i => f (iz i)) := by
  rw [fsum_split (n := n+n) (m := n), fsum_split (n := n) (m := n)]
  rfl

theorem flat_mul (A B : Blocks (Sq K n)) :
    mm (flat A) (flat B) = flat (blockMul A B) := by
  apply funext
  apply three_cases
  all_goals
    intro i
    apply funext
    apply three_cases
    all_goals
      intro j
      unfold mm
      rw [sum_three]
      simp only [flat, ix, iy, iz, concatRows, concatCols, Fin.addCases_left,
        Fin.addCases_right, blockMul, Sq.val_add, Sq.val_mul, mm]

theorem flat_trace (A : Blocks (Sq K n)) :
    trace (flat A) = trace (blockTrace A).val := by
  unfold trace
  rw [sum_three]
  simp only [flat, ix, iy, iz, concatRows, concatCols, Fin.addCases_left,
    Fin.addCases_right, blockTrace, Sq.val_add, fsum_add]

theorem flat_double :
    flat (blockDiag ((1 : Sq K n) + 1)) = fun i j => ident i j + ident i j := by
  have xx (i j : Fin n) : ix i = ix j ↔ i = j := by
    simp [ix, Fin.ext_iff]
  have yy (i j : Fin n) : iy i = iy j ↔ i = j := by
    simp [iy, Fin.ext_iff]
  have zz (i j : Fin n) : iz i = iz j ↔ i = j := by
    simp [iz, Fin.ext_iff]
  have xy (i j : Fin n) : ix i ≠ iy j := by simp [ix, iy, Fin.ext_iff]; omega
  have xz (i j : Fin n) : ix i ≠ iz j := by simp [ix, iz, Fin.ext_iff]; omega
  have yz (i j : Fin n) : iy i ≠ iz j := by simp [iy, iz, Fin.ext_iff]; omega
  apply funext
  apply three_cases
  all_goals
    intro i
    apply funext
    apply three_cases
    all_goals
      intro j
      simp only [ident, xx, yy, zz, xy, xz, yz, Ne.symm (xy j i), Ne.symm (xz j i),
        Ne.symm (yz j i), ite_false, add_zero]
      simp only [flat, blockDiag, ix, iy, iz, concatRows, concatCols, Fin.addCases_left,
        Fin.addCases_right, Sq.val_add, Sq.val_one, Sq.val_zero, ident]

def sumSq (X : Fin m → Sq K n) : Sq K n := ⟨fun i j => fsum fun s => (X s).val i j⟩

theorem flat_sum (X Y Z : Fin m → Sq K n) (i j : Fin (three n)) :
    flat (koszul (sumSq X) (sumSq Y) (sumSq Z)) i j =
      fsum (fun s => flat (koszul (X s) (Y s) (Z s)) i j) := by
  revert i j
  apply three_cases
  all_goals
    intro i
    apply three_cases
    all_goals
      intro j
      simp only [flat, ix, iy, iz, concatRows, concatCols, Fin.addCases_left,
        Fin.addCases_right, koszul, Sq.val_neg, Sq.val_zero, sumSq, fsum_zero, fsum_neg]

end Door25.Lower
