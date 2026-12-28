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

private theorem split {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a <;> cases b <;> first | contradiction | exact ⟨rfl, rfl⟩

def every {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && every p xs

theorem atMember {α : Type} {p : α → Bool} {xs : List α}
    (h : every p xs = true) : ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => exact fun _ hx => nomatch hx
  | cons x xs ih =>
    have s := split (a := p x) (b := every p xs) h
    intro y hy
    cases hy with
    | head => exact s.1
    | tail _ ht => exact ih s.2 _ ht

def increasing : List Nat → Bool
  | [] => true
  | x :: xs => every (Nat.ble (x+1)) xs && increasing xs

theorem ordered {xs : List Nat} (h : increasing xs = true) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have s := split (a := every (Nat.ble (x+1)) xs) (b := increasing xs) h
    exact .cons (fun y hy => Nat.le_of_ble_eq_true (atMember s.1 y hy)) (ih s.2)

def normal (k m : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => (x == 0) && ((xs.length == k) &&
      (increasing (x :: xs) && every (fun a => Nat.ble a m) (x :: xs)))

theorem regular {xs : List Nat} {k m : Nat} (h : normal k m xs = true) :
    xs.length = k+1 ∧ xs.head? = some 0 ∧
    xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, x ≤ m := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    change ((x == 0) && ((xs.length == k) &&
        (increasing (x :: xs) && every (fun a => Nat.ble a m) (x :: xs)))) = true at h
    have a := split h
    have b := split a.2
    have c := split b.2
    exact ⟨congrArg Nat.succ (Nat.eq_of_beq_eq_true b.1),
      congrArg some (Nat.eq_of_beq_eq_true a.1), ordered c.1,
      fun y hy => Nat.le_of_ble_eq_true (atMember c.2 y hy)⟩

def found (m : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => bif x == m then true else found m xs

theorem occurs {m : Nat} {xs : List Nat} (h : found m xs = true) : m ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases e : x == m with
    | true =>
      have eq := Nat.eq_of_beq_eq_true e
      exact eq ▸ List.Mem.head xs
    | false =>
      change (bif x == m then true else found m xs) = true at h
      rw [e] at h
      exact .tail x (ih h)

theorem shapeOf {rows : List (List Nat)} {n k m : Nat}
    (size : rows.length = n) (ok : every (normal k m) rows = true)
    (top : found m rows.flatten = true)
    (count : (allDistances rows).length = n * k * (k+1) / 2) :
    Shape rows n k m :=
  ⟨size, fun r hr => regular (atMember ok r hr), occurs top, count⟩

/-- Read a ten bit index from an untrusted natural number. -/
def indexAt (table d : Nat) : Nat := (table >>> (10 * d)) % 1024

def scan (table start : Nat) : List Nat → Bool
  | [] => true
  | d :: ds => (indexAt table d == start) && scan table (start+1) ds

theorem positions {table start : Nat} {ds : List Nat}
    (h : scan table start ds = true) :
    ds.Nodup ∧ ∀ x ∈ ds, start ≤ indexAt table x := by
  induction ds generalizing start with
  | nil => exact ⟨List.Pairwise.nil, fun _ hx => nomatch hx⟩
  | cons d tail ih =>
    change ((indexAt table d == start) && scan table (start+1) tail) = true at h
    have parts := split h
    have here := Nat.eq_of_beq_eq_true parts.1
    have rest := ih parts.2
    constructor
    · apply List.Pairwise.cons
      · intro x hd same
        cases same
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

#print axioms shapeOf
#print axioms positions
#print axioms certify

