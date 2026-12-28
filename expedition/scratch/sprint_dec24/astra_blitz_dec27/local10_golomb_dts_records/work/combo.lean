import Init

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Thin

/-- The number of occurrences of y in the target list. -/
def copies (y : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => bif x == y then (copies y xs).succ else copies y xs

/-- Each starting mark x contributes the number of targets at x + d. -/
def total (f : Nat → Nat) (d : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => f (x + d) + total f d xs

def reps (a : List Nat) (d : Nat) := total (fun y => copies y a) d a

/-- Check every index from 1 through m, inclusive. -/
def scan (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | m+1 => p (m+1) && scan p m

private theorem splitAnd {b c : Bool} (h : (b && c) = true) :
    b = true ∧ c = true := by
  cases b <;> cases c <;> first | contradiction | exact ⟨rfl, rfl⟩

theorem checked {p : Nat → Bool} {m d : Nat} (h : scan p m = true)
    (hd : 0 < d) (hle : d ≤ m) : p d = true := by
  induction m with
  | zero => exact False.elim (Nat.not_le_of_gt hd hle)
  | succ m ih =>
    have z := splitAnd (b := p (m+1)) (c := scan p m) h
    cases Nat.eq_or_lt_of_le hle with
    | inl e => cases e; exact z.1
    | inr s => exact ih z.2 (Nat.le_of_lt_succ s)

private theorem noCopies {a : List Nat} {m y : Nat} (hy : m < y)
    (h : ∀ x ∈ a, x ≤ m) : copies y a = 0 := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    have hn := Nat.ne_of_lt (Nat.lt_of_le_of_lt (h x (.head _)) hy)
    have he : (x == y) = false := by
      cases e : x == y with
      | false => rfl
      | true => exact False.elim (hn (Nat.eq_of_beq_eq_true e))
    change (bif x == y then (copies y xs).succ else copies y xs) = 0
    rw [he]
    exact ih (fun z hz => h z (.tail x hz))

private theorem isMark {a : List Nat} {z : Nat} (h : copies z a = 1) : z ∈ a := by
  induction a with
  | nil => contradiction
  | cons x xs ih =>
    cases e : x == z with
    | true =>
      have eq := Nat.eq_of_beq_eq_true e
      exact eq ▸ List.Mem.head xs
    | false =>
      change (bif x == z then (copies z xs).succ else copies z xs) = 1 at h
      rw [e] at h
      exact .tail x (ih h)

private theorem outside {a : List Nat} {m d : Nat} (h : ∀ x ∈ a, x ≤ m)
    (hd : m < d) (l : List Nat) : total (fun y => copies y a) d l = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change copies (x+d) a + total (fun y => copies y a) d xs = 0
    rw [noCopies (Nat.lt_of_lt_of_le hd (Nat.le_add_left d x)) h, ih]

-- The numeral is an untrusted lookup table. Only positive indices are needed.
def entry (bits y : Nat) := (Nat.shiftRight bits y) % 2

def tableOK (a : List Nat) (bits m : Nat) :=
  scan (fun y => copies y a == entry bits y) (m+m)

private theorem agrees {f t : Nat → Nat} {m d : Nat}
    (ht : ∀ y, 0 < y → y ≤ m+m → f y = t y) (hd : 0 < d) (hle : d ≤ m)
    (l : List Nat) (hl : ∀ x ∈ l, x ≤ m) :
    total f d l = total t d l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hp := Nat.lt_of_lt_of_le hd (Nat.le_add_left d x)
    have hu := Nat.add_le_add (hl x (.head _)) hle
    change f (x+d) + total f d xs = t (x+d) + total t d xs
    rw [ht _ hp hu, ih (fun z hz => hl z (.tail x hz))]

private theorem same {a : List Nat} {bits m : Nat}
    (ht : tableOK a bits m = true) : ∀ y, 0 < y → y ≤ m+m → copies y a = entry bits y :=
  fun _ hy hu => Nat.eq_of_beq_eq_true (checked
    (p := fun y => copies y a == entry bits y) ht hy hu)

def within (a : List Nat) (g bits d : Nat) :=
  (total (entry bits) d a).ble g

theorem cover {a : List Nat} {m g bits : Nat}
    (hm : ∀ x ∈ a, x ≤ m) (ht : tableOK a bits m = true)
    (h : scan (within a g bits) m = true) :
    ∀ d, 0 < d → reps a d ≤ g := by
  intro d hd
  change total (fun y => copies y a) d a ≤ g
  cases Nat.lt_or_ge m d with
  | inl s =>
    rw [outside hm s]
    exact Nat.zero_le _
  | inr l =>
    rw [agrees (same ht) hd l a hm]
    exact Nat.le_of_ble_eq_true (checked (p := within a g bits) h hd l)

/-- An insertion at any vacant position would violate the bound. -/
def Maximal (g m : Nat) (a : List Nat) :=
  ∀ z, z ≤ m → z ∉ a → ∃ d, 0 < d ∧ g < reps (z :: a) d

-- Byte z of code supplies a proposed excess distance for position z.
def proposed (code z : Nat) := (Nat.shiftRight code (8*z)) % 256

def augmented (bits z y : Nat) :=
  bif z == y then (entry bits y).succ else entry bits y

def blocked (a : List Nat) (g m bits code z : Nat) : Bool :=
  let d := proposed code z
  bif entry bits z == 1 then true else
    (1 : Nat).ble d && (d.ble m && (g+1).ble (total (augmented bits z) d (z :: a)))

theorem maximal {a : List Nat} {g m bits : Nat} (code : Nat)
    (hm : ∀ x ∈ a, x ≤ m) (hz : 0 ∈ a) (ht : tableOK a bits m = true)
    (h : scan (blocked a g m bits code) m = true) : Maximal g m a := by
  intro z hu fresh
  have pos : 0 < z := by
    cases z with
    | zero => exact False.elim (fresh hz)
    | succ _ => exact Nat.succ_pos _
  have test := checked h pos hu
  unfold blocked at test
  cases e : entry bits z == 1 with
  | true =>
    have one := (same ht z pos (Nat.le_trans hu (Nat.le_add_right m m))).trans
      (Nat.eq_of_beq_eq_true e)
    exact False.elim (fresh (isMark one))
  | false =>
    dsimp only at test
    rw [e] at test
    let d := proposed code z
    have check : ((1 : Nat).ble d && (d.ble m &&
        (g+1).ble (total (augmented bits z) d (z :: a)))) = true := test
    have hd : 0 < d := Nat.le_of_ble_eq_true (splitAnd check).1
    have rest := splitAnd (splitAnd check).2
    have le := Nat.le_of_ble_eq_true rest.1
    have he : ∀ y, 0 < y → y ≤ m+m → copies y (z :: a) = augmented bits z y := by
      intro y hp hy
      change (bif z == y then (copies y a).succ else copies y a) = _
      rw [same ht y hp hy]
      rfl
    have lim : ∀ x ∈ z :: a, x ≤ m := by
      intro x hx
      cases hx with
      | head => exact hu
      | tail _ hmem => exact hm x hmem
    refine ⟨d, hd, ?_⟩
    unfold reps
    rw [agrees (f := fun y => copies y (z :: a)) he hd le _ lim]
    exact Nat.le_of_ble_eq_true rest.2

structure Ruler (g n m : Nat) (a : List Nat) : Prop where
  size : a.length = n
  ordered : a.Pairwise (· < ·)
  lower : 0 ∈ a
  upper : m ∈ a
  bounded : ∀ x ∈ a, x ≤ m
  capacity : ∀ d, 0 < d → reps a d ≤ g
  maximality : Maximal g m a
  attained : ∃ d, 0 < d ∧ reps a d = g

theorem Ruler.distinct {g n m : Nat} {a : List Nat} (h : Ruler g n m a) :
    a.Nodup := h.ordered.imp (fun hlt => Nat.ne_of_lt hlt)

/-- Existence of n distinct marks in the one-based interval [1,N]. -/
def Packs (g n N : Nat) : Prop :=
  ∃ a : List Nat, a.length = n ∧ a.Nodup ∧ (∀ x ∈ a, 1 ≤ x ∧ x ≤ N) ∧
    ∀ d, 0 < d → reps a d ≤ g

private theorem shiftCopies (a : List Nat) (x : Nat) :
    copies x.succ (a.map Nat.succ) = copies x a := by
  induction a with
  | nil => rfl
  | cons y ys ih =>
    change (bif y.succ == x.succ then (copies x.succ (ys.map Nat.succ)).succ
            else copies x.succ (ys.map Nat.succ)) = _
    rw [ih]
    rfl

private theorem shiftTotal (a : List Nat) (d : Nat) (l : List Nat) :
    total (fun y => copies y (a.map Nat.succ)) d (l.map Nat.succ) =
    total (fun y => copies y a) d l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change copies (x.succ + d) (a.map Nat.succ) +
      total (fun y => copies y (a.map Nat.succ)) d (xs.map Nat.succ) = _
    rw [Nat.succ_add, shiftCopies, ih]
    rfl

private theorem liftAll {p : Nat → Prop} {a : List Nat} (h : ∀ x ∈ a, p x.succ) :
    ∀ y ∈ a.map Nat.succ, p y := by
  induction a with
  | nil => intro y hy; cases hy
  | cons x xs ih =>
    intro y hy
    cases hy with
    | head => exact h x (.head _)
    | tail _ ht => exact ih (fun z hz => h z (.tail x hz)) y ht

private theorem shiftOrder {a : List Nat} (h : a.Pairwise (· < ·)) :
    (a.map Nat.succ).Pairwise (· < ·) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (liftAll (fun x hx => Nat.succ_lt_succ (h x hx))) ih

theorem Ruler.interval {g n m : Nat} {a : List Nat} (h : Ruler g n m a) :
    Packs g n (m+1) := by
  have len : ∀ l : List Nat, (l.map Nat.succ).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  refine ⟨a.map Nat.succ, (len a).trans h.size, (shiftOrder h.ordered).imp
    (fun lt => Nat.ne_of_lt lt), ?_, ?_⟩
  · exact liftAll (p := fun y => 1 ≤ y ∧ y ≤ m+1)
      (fun x hx => ⟨Nat.succ_pos _, Nat.succ_le_succ (h.bounded x hx)⟩)
  · intro d hd
    unfold reps
    rw [shiftTotal]
    exact h.capacity d hd

#print axioms Ruler.distinct
#print axioms Ruler.interval
