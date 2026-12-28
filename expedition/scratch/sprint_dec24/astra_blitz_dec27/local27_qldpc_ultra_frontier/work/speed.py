from pathlib import Path
import re
s=Path('../work/old.lean').read_text().split('-- BEGIN DATA')[0]
s=s.replace('namespace CyclicChecks','namespace CyclicChecks\nset_option Elab.async false')
s=s.replace('def orth (a b : List Nat) :=\n  a.all fun x => b.all fun y => weight 16 (x &&& y) % 2 == 0','''-- Each lane has 512 bits. Multiplication by the lane mask replicates x.
-- After nine XOR shifts, bit 512*i is the parity of lane i.
def lanes (b : List Nat) : Nat := b.foldl (fun z y => (z <<< 512) ||| y) 0
def broadcast (b : List Nat) : Nat := b.foldl (fun z _ => (z <<< 512) ||| 1) 0
def parityLanes (x : Nat) :=
  let a := x ^^^ (x >>> 1)
  let b := a ^^^ (a >>> 2)
  let c := b ^^^ (b >>> 4)
  let d := c ^^^ (c >>> 8)
  let e := d ^^^ (d >>> 16)
  let f := e ^^^ (e >>> 32)
  let g := f ^^^ (f >>> 64)
  let h := g ^^^ (g >>> 128)
  h ^^^ (h >>> 256)

def orth (a b : List Nat) :=
  let u := broadcast b
  let r := lanes b
  a.all fun x => (parityLanes ((x * u) &&& r) &&& u) == 0''')
s=s.replace('def triangular :','''def pivots : List Nat → Nat
  | [] => 0
  | r :: t => (r ^^^ clear r) ||| pivots t

theorem clearPivots (v : Nat) (t : List Nat) :
    (v &&& pivots t) = 0 ↔ t.all (cleanAt v) = true := by
  induction t with
  | nil => simp [pivots]
  | cons r t ih =>
    simp only [pivots, Nat.and_or_distrib_left, Nat.or_eq_zero_iff, ih,
      List.all_cons, Bool.and_eq_true, cleanAt, beq_iff_eq]
#print axioms clearPivots

def triangular :''').replace('step u u == 0 && t.all (cleanAt u)','step u u == 0 && (u &&& pivots t) == 0').replace('simp only [triangular, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h','simp only [triangular, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, clearPivots] at h')
s=s.replace('def closedRows (p blocks : Nat) (a : List Nat) :=\n  a.all fun x => a.contains (spin p blocks x)','''def turns (p : Nat) : Nat → List Nat → List Nat
  | 0, a => a
  | _+1, [] => []
  | r+1, x :: xs => xs.take (p-1) ++ (x :: turns p r (xs.drop (p-1)))

theorem turnsSub (p r : Nat) (a : List Nat) (x : Nat)
    (h : x ∈ turns p r a) : x ∈ a := by
  induction r generalizing a with
  | zero => exact h
  | succ r ih =>
    cases a with
    | nil => exact h
    | cons y ys =>
      simp only [turns, List.mem_append, List.mem_cons] at h
      rcases h with e | e | e
      · exact List.mem_cons_of_mem _ (List.mem_of_mem_take e)
      · simp [e]
      · exact List.mem_cons_of_mem _ (List.mem_of_mem_drop (ih _ e))
#print axioms turnsSub

def closedRows (p blocks : Nat) (a : List Nat) :=
  a.map (spin p blocks) == turns p blocks a''')
s=s.replace('  simp only [closedRows, List.all_eq_true, List.contains_iff_mem] at h\n  simpa using h','''  intro q hq
  apply List.mem_reverse.mpr
  have eq : a.map (spin p b) = turns p b a := beq_iff_eq.mp h
  apply turnsSub p b a
  rw [← eq]
  exact List.mem_map_of_mem (List.mem_reverse.mp hq)''')
Path('lean/CyclicChecks.lean').write_text(s+'-- BEGIN DATA\nend CyclicChecks\n')
e=Path('../work/orig_emit').read_text()
e=e[:e.index('        "orbitX":')]+'''        "proofX": f"triangular (echelon hX) = true ∧ rank hX = {rx} ∧ orbit {n} {p} {b} {d} hX hZ vX = true",
        "proofZ": f"triangular (echelon hZ) = true ∧ rank hZ = {rz} ∧ orbit {n} {p} {b} {d} hZ hX vZ = true",
'''+e[e.index('    }\n    for name'):]
e=e.replace('hZ vX orbitX','hZ vX proofX.2.2').replace('hX vZ orbitZ','hX vZ proofZ.2.2').replace('triX ranks.1','proofX.1 proofX.2.1').replace('triZ ranks.2.1','proofZ.1 proofZ.2.1').replace('triX (bne','proofX.1 (bne').replace('triZ (bne','proofZ.1 (bne')
e=e.replace('        f"theorem bases', '''        f"theorem ranks : rank hX = {rx} ∧ rank hZ = {rz} ∧ dimension {n} hX hZ = {k} := by",
        "  exact ⟨proofX.2.1, proofZ.2.1, by unfold dimension; rw [proofX.2.1, proofZ.2.1]⟩",
        "#print axioms ranks",
        f"theorem witnessX : logical {n} {d} hX hZ vX = true := allX 0 (by decide)",
        "#print axioms witnessX",
        f"theorem witnessZ : logical {n} {d} hZ hX vZ = true := allZ 0 (by decide)",
        "#print axioms witnessZ",
        f"theorem bases''')
Path('src/emit.py').write_text(e)
