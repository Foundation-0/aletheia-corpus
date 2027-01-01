import HarnessLisp.DataFlow

/-! Unary application graphs and the tree-calculus version of Gödel
    universality. A parameterized partial computation admits a total
    compiler. Its output serves as a program on every input. -/
namespace HarnessLisp.Unary
open DataFlow RichTree RichTree.X

abbrev Graph := X → X → X → Prop

def Effective (U : Graph) :=
  ∃ F, Program F ∧ ∀ p x y, U p x y ↔ F (cell p x) y

def Universal (U : Graph) :=
  ∀ F, Program F → ∃ c, Total c ∧ ∀ p x y, U (c p) x y ↔ F (cell p x) y

def Godel (U : Graph) := Effective U ∧ Universal U

def Hosts (U : Graph) (A : Field) :=
  ∀ F, Program F → ∃ k, ∀ p x y, U (A.pack k p) x y ↔ F (cell p x) y

structure Renaming (U V : Graph) where
  code : X → X
  undo : X → X
  encode : Total code
  decode : Total undo
  left : ∀ x, undo (code x) = x
  right : ∀ y, code (undo y) = y
  calls : ∀ p x y, U p x y ↔ V (code p) (code x) (code y)

end HarnessLisp.Unary
