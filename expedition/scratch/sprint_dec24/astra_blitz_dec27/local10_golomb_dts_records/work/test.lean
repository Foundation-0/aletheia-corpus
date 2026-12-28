import Init

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Thin
def copies (y : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => bif x == y then (copies y xs).succ else copies y xs

def pairs (targets : List Nat) (d : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => copies (x + d) targets + pairs targets d xs

def reps (a : List Nat) (d : Nat) := pairs a d a

def scan (a : List Nat) (g : Nat) : Nat → Bool
  | 0 => true
  | m+1 => (reps a (m+1)).ble g && scan a g m

theorem splitAnd {b c : Bool} (h : (b && c) = true) : b = true ∧ c = true := by
  cases b <;> cases c <;> exact (by first | contradiction | exact ⟨rfl,rfl⟩)

theorem checked {a : List Nat} {g m d : Nat} (h : scan a g m = true)
    (hd : 0 < d) (hle : d ≤ m) : reps a d ≤ g := by
  induction m with
  | zero => exact False.elim (Nat.not_le_of_gt hd hle)
  | succ m ih =>
    have z := splitAnd (b := (reps a (m+1)).ble g) (c := scan a g m) h
    cases Nat.eq_or_lt_of_le hle with
    | inl e => cases e; exact Nat.le_of_ble_eq_true z.1
    | inr s => exact ih z.2 (Nat.le_of_lt_succ s)

theorem noCopies {a : List Nat} {m y : Nat} (hy : m < y)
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

theorem cover {a : List Nat} {m g : Nat} (hm : ∀ x ∈ a, x ≤ m)
    (h : scan a g m = true) : ∀ d, 0 < d → reps a d ≤ g := by
  intro d hd
  cases Nat.lt_or_ge m d with
  | inl s =>
    change pairs a d a ≤ g
    rw [outside hm s]
    exact Nat.zero_le _
  | inr l => exact checked h hd l

def test := [0, 1, 2, 9, 16, 20, 23, 26, 36, 41, 53, 62, 67, 84, 90, 96, 100, 108, 119, 127, 128, 130, 132]
theorem ord : test.Pairwise (· < ·) := by decide
theorem hm : ∀ x ∈ test, x ≤ 132 := by decide
theorem inn : 0 ∈ test ∧ 132 ∈ test := by decide
theorem all : ∀ d, 0 < d → reps test d ≤ 3 := cover hm (by decide +kernel)
#print axioms ord
#print axioms hm
#print axioms inn
#print axioms all
