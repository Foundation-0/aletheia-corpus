import HarnessLisp.DataFlow

/-! Constructive back-and-forth on transparent fields.
    The header pair remains a data argument throughout. -/
namespace HarnessLisp.DataRoute
open DataFlow RichTree RichTree.X
variable (A B : Field)

def push (E : Field) (k d a : X) := E.pack k (cell d a)
def prev (E : Field) (z : X) := r (E.payload z)

theorem undo (E : Field) (k d a : X) : prev E (push E k d a) = a := by
  simp [prev,push,E.extract,r]

theorem larger (E : Field) (k d a : X) : sizeOf a < sizeOf (push E k d a) := by
  apply Nat.lt_of_lt_of_le _ (E.room k (cell d a))
  simp
  omega

def F (B : Field) (d a : X) := push B (r d) d a
def G (A : Field) (d b : X) := push A (l d) d b
def parent (a : X) := prev B (prev A a)

theorem decreases {d a : X} (g : G A d (prev A a) = a)
    (f : F B d (parent A B a) = prev A a) : sizeOf (parent A B a) < sizeOf a := by
  exact Nat.lt_trans (Nat.lt_of_lt_of_eq (larger B (r d) d _) (congrArg sizeOf f))
    (Nat.lt_of_lt_of_eq (larger A (l d) d _) (congrArg sizeOf g))

def yes : X := nil
def no : X := cell nil nil

/-- Trace predecessors in pairs until one side has none. -/
def mark (d a : X) : X :=
  if _g : G A d (prev A a) = a then
    if _f : F B d (parent A B a) = prev A a then
      mark d (parent A B a)
    else no
  else yes
termination_by sizeOf a
decreasing_by exact decreases A B _g _f

theorem chain (d a : X) : mark A B d (G A d (F B d a)) = mark A B d a := by
  rw [mark]
  simp only [parent,G,F,undo,↓reduceDIte]

theorem incoming {d a : X} (m : mark A B d a ≠ yes) : G A d (prev A a) = a := by
  by_cases h : G A d (prev A a) = a
  · exact h
  · rw [mark,dif_neg h] at m
    exact (m rfl).elim

theorem outgoing {d b : X} (m : mark A B d (G A d b) = yes) :
    F B d (prev B b) = b := by
  have e : prev A (G A d b) = b := undo _ _ _ _
  by_cases h : F B d (prev B b) = b
  · exact h
  rw [mark] at m
  simp only [parent,e,↓reduceDIte,h] at m
  cases m

def go (d a : X) := if mark A B d a = yes then F B d a else prev A a
def back (d b : X) := if mark A B d (G A d b) = yes then prev B b else G A d b

theorem left (d a : X) : back A B d (go A B d a) = a := by
  unfold go
  split
  · rename_i h
    rw [back,chain,if_pos h]
    exact undo _ _ _ _
  · rename_i h
    rw [back,incoming A B h,if_neg h]

theorem right (d b : X) : go A B d (back A B d b) = b := by
  unfold back
  split
  · rename_i h
    have e := outgoing A B h
    have m := chain A B d (prev B b)
    rw [e,h] at m
    rw [go,if_pos m.symm,e]
  · rename_i h
    rw [go,if_neg h]
    exact undo _ _ _ _

/-- Every pair used by the permutation is backed by one of
    the two independently constructed compilers. -/
theorem edge (d a : X) :
    go A B d a = F B d a ∨ a = G A d (go A B d a) := by
  unfold go
  split
  · exact Or.inl rfl
  · rename_i h
    exact Or.inr (incoming A B h).symm

end HarnessLisp.DataRoute
