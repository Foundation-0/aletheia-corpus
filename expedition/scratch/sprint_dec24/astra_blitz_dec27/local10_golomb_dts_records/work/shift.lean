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
