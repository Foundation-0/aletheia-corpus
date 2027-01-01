import HarnessLisp.Unmarked
import HarnessLisp.PlainTree

/-! A software reference with a single domain of data, programs and live
    images. The observable machine exposes only partial execution. -/
namespace HarnessLisp.RichTree
open Unmarked

open X

def num : Nat → X
  | 0 => nil
  | n+1 => cell nil (num n)

def tag : X → Nat
  | nil => 0
  | cell nil b => tag b + 1
  | cell (cell _ _) _ => 11

inductive Op where
  | cons | save | peek | keep | left | right | zero | fail
  | lit (v : X)
  | seq (p q : X)
  | fork (p q : X)
  | app (p q : X)
  | cond (p q : X)

def decode : X → Op
  | nil => .cons
  | cell a b =>
    match tag a, b with
    | 0, _ => .save
    | 1, _ => .peek
    | 2, _ => .keep
    | 3, _ => .left
    | 4, _ => .right
    | 5, _ => .zero
    | 6, x => .lit x
    | 7, cell p q => .seq p q
    | 8, cell p q => .fork p q
    | 9, cell p q => .app p q
    | 10, cell p q => .cond p q
    | _, _ => .fail

def save := cell nil nil
def peek := cell (num 1) nil
def keep := cell (num 2) nil
def left := cell (num 3) nil
def right := cell (num 4) nil
def zero := cell (num 5) nil
def lit (x : X) := cell (num 6) x
def seq (p q : X) := cell (num 7) (cell p q)
def fork (p q : X) := cell (num 8) (cell p q)
def app (p q : X) := cell (num 9) (cell p q)
def cond (p q : X) := cell (num 10) (cell p q)

/-- Finite derivations are terminating executions. The function and
    argument in app are both computed at run time. Effects run left to right. -/
inductive Use : X → Op → X → X → X → Prop where
  | cons {s x} : Use s .cons x (cell x s) s
  | save {s x} : Use s .save x x x
  | peek {s x} : Use s .peek x s s
  | keep {s x} : Use s .keep x x s
  | left {s x y} : Use s .left (cell x y) x s
  | right {s x y} : Use s .right (cell x y) y s
  | zero {s} : Use s .zero nil nil s
  | lit {s x v} : Use s (.lit v) x v s
  | seq {s p q x y t z u} : Use s (decode p) x y t → Use t (decode q) y z u →
      Use s (.seq p q) x z u
  | fork {s p q x y t z u} : Use s (decode p) x y t → Use t (decode q) x z u →
      Use s (.fork p q) x (cell y z) u
  | app {s p q x a t b u y v} : Use s (decode p) x a t → Use t (decode q) x b u →
      Use u (decode a) b y v → Use s (.app p q) x y v
  | yes {s p q y u} : Use s (decode p) nil y u → Use s (.cond p q) nil y u
  | no {s p q a b y u} : Use s (decode q) (cell a b) y u → Use s (.cond p q) (cell a b) y u

theorem deterministic {s o x y u z v} (h : Use s o x y u) (k : Use s o x z v) :
    y = z ∧ u = v := by
  induction h generalizing z v with
  | seq _ _ a b =>
    cases k with | seq r t => obtain ⟨rfl,rfl⟩ := a r; exact b t
  | fork _ _ a b =>
    cases k with | fork r t =>
      obtain ⟨rfl,rfl⟩ := a r
      obtain ⟨rfl,rfl⟩ := b t
      exact ⟨rfl,rfl⟩
  | app _ _ _ a b c =>
    cases k with | app r t j =>
      obtain ⟨rfl,rfl⟩ := a r
      obtain ⟨rfl,rfl⟩ := b t
      exact c j
  | yes _ a | no _ a => cases k; apply a; assumption
  | _ => cases k; exact ⟨rfl,rfl⟩

def T : System where
  X := X
  S := X
  start := nil
  run s p := Use s (decode p)
  det := deterministic

end HarnessLisp.RichTree
