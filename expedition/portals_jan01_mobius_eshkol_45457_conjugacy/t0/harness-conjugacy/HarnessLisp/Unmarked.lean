import Std

/-! A deterministic partial dynamics with no named instructions, code
    constructors, implementation predicates, or required representation. -/
namespace HarnessLisp.Unmarked

structure System where
  X : Type
  S : Type
  start : S
  run : S → X → X → X → S → Prop
  det : ∀ {s p x y u z v}, run s p x y u → run s p x z v → y = z ∧ u = v

namespace System
variable (M : System)

def Serial (p q r : M.X) : Prop :=
  ∀ s x z v, M.run s r x z v ↔ ∃ y u, M.run s p x y u ∧ M.run u q y z v

def Closed : Prop := ∀ p q, ∃ r, M.Serial p q r

/-- A uniform internal self-application experiment. -/
def Reflective : Prop :=
  ∃ d, ∀ s p y u, M.run s d p y u ↔ M.run s p p y u

/-- One possible record of a growing live image. This is a witness, not
    part of the operational signature. Its indices count from newest. -/
structure Image where
  log : M.S → List M.X
  empty : log M.start = []
  inspect : ∀ i : Nat, ∃ r, ∀ s p, (log s)[i]? = some p → ∀ x, M.run s r x p s
  invoke : ∀ i : Nat, ∃ d, ∀ s p, (log s)[i]? = some p → ∀ x y u,
    M.run s d x y u ↔ M.run s p x y u
  grow : ∀ s p, ∃ d x t, M.run s d x p t ∧ log t = p :: log s

def Extensible : Prop := Nonempty M.Image

structure Capable : Prop where
  inhabited : Nonempty M.X
  reflect : M.Reflective
  extend : M.Extensible
  closed : M.Closed

/-- Stronger conditions used only to stress-test counterexamples.
    Live code can be installed, compiled and executed internally. -/
structure Strong where
  image : M.Image
  install : ∃ d, ∀ s p, ∃ t, M.run s d p p t ∧ image.log t = p :: image.log s
  build : ∃ d, ∀ s p, (image.log s)[0]? = some p → ∀ q,
    ∃ r, M.run s d q r s ∧ M.Serial p q r
  execute : ∃ d, ∀ s x, (image.log s)[0]? = some x → ∀ p y u,
    M.run s d p y u ↔ M.run s p x y u

def Succeeds (s : M.S) (p x : M.X) : Prop := ∃ y u, M.run s p x y u

/-- Agreement even in the particularly simple experiment with just one
    successful run as observation. A richer equivalence must imply this. -/
def Agree (x y : M.X) : Prop := ∀ s d, M.Succeeds s d x ↔ M.Succeeds s d y

def Reachable (s : M.S) : Prop :=
  ∀ P : M.S → Prop, P M.start →
    (∀ {t p x y u}, P t → M.run t p x y u → P u) → P s

def Separated : Prop :=
  ∀ x y, (∀ s, M.Reachable s → ∀ d, M.Succeeds s d x ↔ M.Succeeds s d y) → x = y

end System

structure Hom (M N : System) where
  code : M.X → N.X
  state : M.S → N.S
  start : state M.start = N.start
  run : ∀ {s p x y u}, M.run s p x y u →
    N.run (state s) (code p) (code x) (code y) (state u)

def Hom.id (A : System) : Hom A A where
  code x := x
  state s := s
  start := rfl
  run h := h

def Hom.comp {M N P : System} (g : Hom N P) (f : Hom M N) : Hom M P where
  code x := g.code (f.code x)
  state s := g.state (f.state s)
  start := (congrArg g.state f.start).trans g.start
  run r := g.run (f.run r)

end HarnessLisp.Unmarked
