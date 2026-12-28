import Init

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Triangles

/-- For each left endpoint, subtract it from every mark to its right. -/
def distances : List Nat → List Nat
  | [] => []
  | a :: rest => (rest.map (fun b => b - a)) ++ distances rest

def allDistances (rows : List (List Nat)) : List Nat :=
  rows.flatMap distances

/-- Shape, normalization, order, scope attained, and number of distances. -/
def Shape (rows : List (List Nat)) (n k m : Nat) : Prop :=
  rows.length = n ∧
  (∀ row ∈ rows, row.length = k + 1 ∧ row.head? = some 0 ∧
    row.Pairwise (· < ·) ∧ ∀ x ∈ row, x ≤ m) ∧
  m ∈ rows.flatten ∧
  (allDistances rows).length = n * k * (k+1) / 2

def DTS (rows : List (List Nat)) (n k m : Nat) : Prop :=
  Shape rows n k m ∧ (allDistances rows).Nodup

def Improves (n k m previous : Nat) : Prop :=
  (∃ rows, DTS rows n k m) ∧ m < previous

/-- Read a ten bit index from an untrusted natural number. -/
def indexAt (table d : Nat) : Nat := (table >>> (10 * d)) % 1024

def scan (table start : Nat) : List Nat → Bool
  | [] => true
  | d :: ds => (indexAt table d == start) && scan table (start+1) ds

theorem positions {table start : Nat} {ds : List Nat}
    (h : scan table start ds = true) :
    ds.Nodup ∧ ∀ x ∈ ds, start ≤ indexAt table x := by
  induction ds generalizing start with
  | nil => exact ⟨List.nodup_nil, fun _ hx => nomatch hx⟩
  | cons d tail ih =>
    change ((indexAt table d == start) && scan table (start+1) tail) = true at h
    have parts := Bool.and_eq_true_iff.mp h
    have here := Nat.eq_of_beq_eq_true parts.1
    have rest := ih parts.2
    constructor
    · apply List.nodup_cons.mpr
      constructor
      · intro hd
        have bad := rest.2 d hd
        rw [here] at bad
        exact Nat.lt_irrefl _ bad
      · exact rest.1
    · intro x hx
      cases hx with
      | head => exact Nat.le_of_eq here.symm
      | tail _ ht => exact Nat.le_of_lt (rest.2 x ht)

theorem certify {rows : List (List Nat)} {n k m previous : Nat} (table : Nat)
    (shape : Shape rows n k m) (check : scan table 1 (allDistances rows) = true)
    (smaller : m < previous) : Improves n k m previous :=
  ⟨⟨rows, shape, (positions check).1⟩, smaller⟩

#print axioms positions
#print axioms certify

