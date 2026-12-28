import Init

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Thin

/-- The number of occurrences of y in the target list. -/
def copies (y : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => bif x == y then (copies y xs).succ else copies y xs

/-- Each starting mark x contributes the number of targets at x + d. -/
def pairs (targets : List Nat) (d : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => copies (x + d) targets + pairs targets d xs

def reps (a : List Nat) (d : Nat) := pairs a d a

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

theorem outside {a : List Nat} {m d : Nat} (h : ∀ x ∈ a, x ≤ m)
    (hd : m < d) (l : List Nat) : pairs a d l = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change copies (x+d) a + pairs a d xs = 0
    rw [noCopies (Nat.lt_of_lt_of_le hd (Nat.le_add_left d x)) h, ih]

-- A numerical lookup table. Its agreement with copies is itself checked.
def entry (bits y : Nat) := (Nat.shiftRight bits y) % 2
def lookupPairs (bits d : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => entry bits (x+d) + lookupPairs bits d xs

def tableOK (a : List Nat) (bits m : Nat) :=
  scan (fun y => copies y a == entry bits y) (m+m)

private theorem agrees {a : List Nat} {bits m d : Nat}
    (ht : tableOK a bits m = true) (hd : 0 < d) (hle : d ≤ m)
    (l : List Nat) (hl : ∀ x ∈ l, x ≤ m) :
    pairs a d l = lookupPairs bits d l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hp := Nat.lt_of_lt_of_le hd (Nat.le_add_left d x)
    have hu := Nat.add_le_add (hl x (.head _)) hle
    have he := Nat.eq_of_beq_eq_true (checked
      (p := fun y => copies y a == entry bits y) ht hp hu)
    change copies (x+d) a + pairs a d xs = entry bits (x+d) + lookupPairs bits d xs
    rw [he, ih (fun z hz => hl z (.tail x hz))]

theorem cover {a : List Nat} {m g : Nat} (bits : Nat)
    (hm : ∀ x ∈ a, x ≤ m) (ht : tableOK a bits m = true)
    (h : scan (fun d => (lookupPairs bits d a).ble g) m = true) :
    ∀ d, 0 < d → reps a d ≤ g := by
  intro d hd
  change pairs a d a ≤ g
  cases Nat.lt_or_ge m d with
  | inl s =>
    rw [outside hm s]
    exact Nat.zero_le _
  | inr l =>
    rw [agrees ht hd l a hm]
    exact Nat.le_of_ble_eq_true (checked (p := fun j => (lookupPairs bits j a).ble g) h hd l)

structure Ruler (g n m : Nat) (a : List Nat) : Prop where
  size : a.length = n
  ordered : a.Pairwise (· < ·)
  lower : 0 ∈ a
  upper : m ∈ a
  bounded : ∀ x ∈ a, x ≤ m
  capacity : ∀ d, 0 < d → reps a d ≤ g
  attained : ∃ d, 0 < d ∧ reps a d = g

theorem Ruler.distinct {g n m : Nat} {a : List Nat} (h : Ruler g n m a) :
    a.Nodup := h.ordered.imp (fun hlt => Nat.ne_of_lt hlt)


def a3_23 : List Nat := [0, 1, 2, 9, 16, 20, 23, 26, 36, 41, 53, 62, 67, 84, 90, 96, 100, 108, 119, 127, 128, 130, 132]

theorem bound3_23 : Ruler 3 23 132 a3_23 ∧ 132 < 144 := by
  have hm : ∀ x ∈ a3_23, x ≤ 132 := by decide
  refine ⟨⟨rfl, by decide, .head _, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))), hm, ?_, ⟨1, by decide, by decide⟩⟩, by decide⟩
  exact cover 7316735828664759126572820347976296759815 hm (by decide +kernel) (by decide +kernel)

#print axioms bound3_23

#print axioms Ruler.distinct
#print axioms cover
#print axioms entry
