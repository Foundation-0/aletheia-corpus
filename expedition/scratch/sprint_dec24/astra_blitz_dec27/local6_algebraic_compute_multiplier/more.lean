
-- Columns reduced modulo two, with the first row in the least significant bit.
-- A linear stage must create each non-input mask on some addition wire.
def uMask : List Nat := [15,2,6,1,13,9,5,15]
def vMask : List Nat := [15,1,3,6,8,12,15,5]
def wMask : List Nat := [4,15,5,15,15,10,9,12]

def needs (xs : List Nat) : List Nat :=
  (xs.filter (fun x => ![0,1,2,4,8].contains x)).eraseDups

-- u, v and wt list the gate results in the two forward input circuits
-- and the transposed output circuit. The edge count for reversing an
-- eight-input, four-output addition circuit with no unused wires is
-- wt.length + 8 = post + 4.
theorem fixed_factor_floor (u v wt : List Nat) (post : Nat)
    (hu : needs uMask ⊆ u) (hv : needs vMask ⊆ v) (hw : needs wMask ⊆ wt)
    (edges : wt.length + 8 = post + 4) :
    19 ≤ u.length + v.length + post := by
  have a := List.Nodup.length_le_of_subset (show (needs uMask).Nodup by decide) hu
  have b := List.Nodup.length_le_of_subset (show (needs vMask).Nodup by decide) hv
  have c := List.Nodup.length_le_of_subset (show (needs wMask).Nodup by decide) hw
  change 5 ≤ u.length at a
  change 5 ≤ v.length at b
  change 5 ≤ wt.length at c
  omega

#print axioms fixed_factor_floor
