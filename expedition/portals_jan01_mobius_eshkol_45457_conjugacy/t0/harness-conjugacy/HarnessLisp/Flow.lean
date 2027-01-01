import HarnessLisp.PlainTree

/-! First-order recursive computations on serialized data. No program
    representation, mutable store, application, evaluator or machine
    instruction table is part of the language. -/
namespace HarnessLisp.Flow
open RichTree RichTree.X

inductive C where
  | copy
  | lit (a : X)
  | fst
  | snd
  | pair (p q : C)
  | thenDo (p q : C)
  | branch (l r : C)
  | choose (test l r : C)
  | stop
  | recur

inductive Step (b : C) : C → X → X → Prop where
  | copy {x} : Step b .copy x x
  | lit {x v} : Step b (.lit v) x v
  | fst {x y} : Step b .fst (cell x y) x
  | snd {x y} : Step b .snd (cell x y) y
  | pair {p q x y z} : Step b p x y → Step b q x z → Step b (.pair p q) x (cell y z)
  | thenDo {p q x y z} : Step b p x y → Step b q y z → Step b (.thenDo p q) x z
  | yes {l r y} : Step b l nil y → Step b (.branch l r) nil y
  | no {l r x z y} : Step b r (cell x z) y → Step b (.branch l r) (cell x z) y
  | chooseNil {test l r x y} : Step b test x nil → Step b l x y → Step b (.choose test l r) x y
  | chooseCell {test l r x a c y} : Step b test x (cell a c) → Step b r x y → Step b (.choose test l r) x y
  | recur {x y} : Step b b x y → Step b .recur x y

def Effective (F : X → X → Prop) : Prop := ∃ b, ∀ x y, F x y ↔ Step b b x y

/-- Inputs are (parameter, (snapshot, argument)).
    The result is (return value, final snapshot). -/
def Executes (b : C) (p s x y t : X) : Prop := Step b b (cell p (cell s x)) (cell y t)

end HarnessLisp.Flow

namespace HarnessLisp.DataFlow
open RichTree

abbrev Run := X → X → X → X → X → Prop

end HarnessLisp.DataFlow
