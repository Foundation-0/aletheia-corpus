import Door29.Targets

/-!
# Polarization certificates

An upper triangular index (i,j) selects eᵢ if i=j and eᵢ+eⱼ otherwise.
These are the 36 or 28 substitutions in the Door 25 verifier. The last two
indices select the right basis input and output entry.
-/

namespace Door25.Lower

def probe (i j : Nat) : Vec :=
  if i = j then unit i else fun k => unit i k + unit j k

def dot (n : Nat) (x y : Vec) : Int :=
  ((List.range n).map fun i => x i * y i).sum

def splitNorm (x : Vec) : Int :=
  dot 4 x x - dot 4 (fun i => x (i+4)) (fun i => x (i+4))

def inverseTest (op : Vec → Vec → Vec) (q : Vec → Int)
    (x : Vec) (j k : Nat) : Bool :=
  let y := unit j
  let z := q x * y k
  op (bar x) (op x y) k == z && op x (op (bar x) y) k == z

def compactTest (x : Vec) (j k : Nat) : Bool :=
  inverseTest compact (fun z => dot 8 z z) x j k &&
  compact (bar x) (unit j) k == compact x (unit k) j

def fanoTest (x : Vec) (j k : Nat) : Bool :=
  let y := unit j
  fano x (fano x y) k == x k * dot 7 x y - dot 7 x x * y k &&
  fano x y k == -fano x (unit k) j

def checkProbes (n : Nat) (test : Vec → Nat → Nat → Bool) : Bool :=
  (List.range n).all fun i => (List.range n).all fun l =>
    decide (l < i) || (List.range n).all fun j => (List.range n).all fun k =>
      test (probe i l) j k

set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

theorem split_probes : checkProbes 8 (inverseTest split splitNorm) = true := by
  decide +kernel

theorem compact_probes : checkProbes 8 compactTest = true := by
  decide +kernel

theorem fano_probes : checkProbes 7 fanoTest = true := by
  decide +kernel


theorem probe_entry {n : Nat} {test : Vec → Nat → Nat → Bool}
    (h : checkProbes n test = true) (i l j k : Fin n) (hil : i ≤ l) :
    test (probe i l) j k = true := by
  simp only [checkProbes, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  have t := h i i.isLt l l.isLt
  exact t.resolve_left (Nat.not_lt_of_ge hil) j j.isLt k k.isLt

theorem split_polarization (i l j k : Fin 8) (hil : i ≤ l) :
    let x := probe i l
    let y := unit j
    split (bar x) (split x y) k = splitNorm x * y k ∧
    split x (split (bar x) y) k = splitNorm x * y k := by
  simpa only [inverseTest, Bool.and_eq_true, beq_iff_eq] using
    probe_entry split_probes i l j k hil

theorem compact_polarization (i l j k : Fin 8) (hil : i ≤ l) :
    let x := probe i l
    let y := unit j
    (compact (bar x) (compact x y) k = dot 8 x x * y k ∧
     compact x (compact (bar x) y) k = dot 8 x x * y k) ∧
    compact (bar x) y k = compact x (unit k) j := by
  simpa only [compactTest, inverseTest, Bool.and_eq_true, beq_iff_eq] using
    probe_entry compact_probes i l j k hil

theorem fano_polarization (i l j k : Fin 7) (hil : i ≤ l) :
    let x := probe i l
    let y := unit j
    fano x (fano x y) k = x k * dot 7 x y - dot 7 x x * y k ∧
    fano x y k = -fano x (unit k) j := by
  simpa only [fanoTest, Bool.and_eq_true, beq_iff_eq] using
    probe_entry fano_probes i l j k hil

end Door25.Lower
