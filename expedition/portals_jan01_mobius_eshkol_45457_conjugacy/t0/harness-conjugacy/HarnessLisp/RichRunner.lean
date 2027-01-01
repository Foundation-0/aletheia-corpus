import HarnessLisp.RichTree

/-! The depth bound applies to the evaluation tree. A failed bounded
    run alone says nothing about the existence of a deeper derivation. -/
namespace HarnessLisp.RichTree
open X

def runOp : Nat → X → Op → X → Option (X × X)
  | 0, _, _, _ => none
  | n + 1, s, o, x =>
    match o, x with
    | .cons, _ => some (cell x s,s)
    | .save, _ => some (x,x)
    | .peek, _ => some (s,s)
    | .keep, _ => some (x,s)
    | .left, cell a _ => some (a,s)
    | .right, cell _ b => some (b,s)
    | .zero, nil => some (nil,s)
    | .lit v, _ => some (v,s)
    | .seq p q, _ =>
      (runOp n s (decode p) x).bind fun (y,t) =>
        runOp n t (decode q) y
    | .fork p q, _ =>
      (runOp n s (decode p) x).bind fun (y,t) =>
        (runOp n t (decode q) x).map fun (z,u) => (cell y z,u)
    | .app p q, _ =>
      (runOp n s (decode p) x).bind fun (a,t) =>
        (runOp n t (decode q) x).bind fun (b,u) =>
          runOp n u (decode a) b
    | .cond p _, nil => runOp n s (decode p) nil
    | .cond _ q, cell a b => runOp n s (decode q) (cell a b)
    | _, _ => none

def runFuel (n : Nat) (s p x : X) : Option (X × X) := runOp n s (decode p) x

theorem runOp_sound {n : Nat} {s o x y u}
    (h : runOp n s o x = some (y,u)) : Use s o x y u := by
  induction n generalizing s o x y u with
  | zero => cases h
  | succ n ih =>
    cases o with
    | seq p q =>
      simp only [runOp, Option.bind_eq_some_iff] at h
      obtain ⟨⟨_,_⟩, a, b⟩ := h
      exact .seq (ih a) (ih b)
    | fork p q =>
      simp only [runOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨_,_⟩, a, ⟨_,_⟩, b, e⟩ := h
      cases e
      exact .fork (ih a) (ih b)
    | app p q =>
      simp only [runOp, Option.bind_eq_some_iff] at h
      obtain ⟨⟨_,_⟩, a, ⟨_,_⟩, b, c⟩ := h
      exact .app (ih a) (ih b) (ih c)
    | cond p q =>
      cases x with
      | nil => exact .yes (ih h)
      | cell a b => exact .no (ih h)
    | left | right | zero => cases x <;> simp only [runOp] at h <;> cases h <;> constructor
    | _ => simp only [runOp] at h <;> cases h <;> constructor

theorem runOp_complete {s o x y u} (h : Use s o x y u) :
    ∃ m, ∀ n ≥ m, runOp n s o x = some (y,u) := by
  induction h with
  | seq _ _ a b | fork _ _ a b =>
    obtain ⟨i,hi⟩ := a
    obtain ⟨j,hj⟩ := b
    refine ⟨max i j + 1, ?_⟩
    rintro (_|n) hn
    · omega
    · simp [runOp,hi n (by omega),hj n (by omega)]
  | app _ _ _ a b c =>
    obtain ⟨i,hi⟩ := a
    obtain ⟨j,hj⟩ := b
    obtain ⟨k,hk⟩ := c
    refine ⟨max (max i j) k + 1, ?_⟩
    rintro (_|n) hn
    · omega
    · simp [runOp,hi n (by omega),hj n (by omega),hk n (by omega)]
  | yes _ a | no _ a =>
    obtain ⟨i,hi⟩ := a
    refine ⟨i+1, ?_⟩
    rintro (_|n) hn
    · omega
    · exact hi n (by omega)
  | _ =>
    refine ⟨1, ?_⟩
    rintro (_|n) hn
    · omega
    · rfl

theorem runFuel_sound {n s p x y u} (h : runFuel n s p x = some (y,u)) : T.run s p x y u :=
  runOp_sound h

theorem runFuel_complete {s p x y u : X} (h : T.run s p x y u) :
    ∃ m, ∀ n ≥ m, runFuel n s p x = some (y,u) :=
  runOp_complete h

theorem run_iff_fuel {s p x y u : X} :
    T.run s p x y u ↔ ∃ n, runFuel n s p x = some (y,u) := by
  constructor
  · intro h
    obtain ⟨m,k⟩ := runFuel_complete h
    exact ⟨m,k m (Nat.le_refl _)⟩
  · rintro ⟨n,h⟩
    exact runFuel_sound h

-- A predicate with two answers and no effects.
#guard runFuel 2 nil (cond (lit save) (lit nil)) nil == some (save,nil)
#guard runFuel 2 nil (cond (lit save) (lit nil)) keep == some (nil,nil)
-- The unselected arm would fail on this input.
#guard runFuel 2 nil (cond keep left) nil == some (nil,nil)
-- Run a program retrieved from the image.
#guard runFuel 3 (seq right left) (app peek keep) (cell nil (cell save nil)) ==
  some (save,seq right left)
-- Construct a sequence from its two operands and execute it on a fresh argument.
#guard runFuel 4 nil (app (fork (lit (num 7)) keep) (lit (cell nil save))) (cell right save) ==
  some (save,save)

end HarnessLisp.RichTree
