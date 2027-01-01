import HarnessLisp.Flow

/-! A call-independent class of partial data transformations, and
    a transparent parameter field in a serialized software artifact. -/
namespace HarnessLisp.DataFlow
open RichTree RichTree.X

def l : X → X
  | nil => nil
  | cell a _ => a

def r : X → X
  | nil => nil
  | cell _ b => b

/-- Finite iteration of a data transition. The result of the transition
    contains a stop flag (nil means done) and one datum. -/
inductive Trace (next : X → X) : X → X → Prop where
  | done {x y} : next x = cell nil y → Trace next x y
  | more {x a b t y} : next x = cell (cell a b) t → Trace next t y → Trace next x y

/-- Total data manipulation. No requests to a runtime. -/
inductive Total : (X → X) → Prop where
  | circuit {f g} (b : Flow.C) : Total g → (∀ x, Flow.Step b b (g x) (f x)) → Total f
  | copy : Total (fun x => x)
  | lit (a) : Total (fun _ => a)
  | fst : Total l
  | snd : Total r
  | pair {f g} : Total f → Total g → Total (fun x => cell (f x) (g x))
  | comp {f g} : Total f → Total g → Total (fun x => g (f x))
  | test {f g h k} : Total f → Total g → Total h → Total k →
      Total (fun x => if f x = g x then h x else k x)
  | loop {next f} : Total next → (∀ x, Trace next x (f x)) → Total f

/-- Independent, first-order partial computations. A family gets
    its parameter and input as plain data, including the snapshot. -/
inductive Program : (X → X → Prop) → Prop where
  | base (b : Flow.C) : Program (Flow.Step b b)
  | total {f} : Total f → Program (fun x y => f x = y)
  | comp {F G} : Program F → Program G → Program (fun x z => ∃ y, F x y ∧ G y z)
  | branch {f F G} : Total f → Program F → Program G →
      Program (fun x y => if f x = nil then F x y else G x y)
  | pair {F G} : Program F → Program G →
      Program (fun x z => ∃ a b, F x a ∧ G x b ∧ cell a b = z)

def Action (F : X → X → Prop) (p s x y t : X) := F (cell p (cell s x)) (cell y t)

/-- One recoverable field. No recognition of all valid artifacts and
    no inverse on the header are required. -/
structure Field where
  pack : X → X → X
  payload : X → X
  extract : ∀ k p, payload (pack k p) = p
  room : ∀ k p, sizeOf p ≤ sizeOf (pack k p)
  make : Total (fun z => pack (l z) (r z))
  get : Total payload

def Effective (R : Run) :=
  ∃ F, Program F ∧ ∀ s p x y t, R s p x y t ↔ Action F p s x y t

def Complete (R : Run) :=
  Effective R ∧ ∃ e : Field, ∀ F, Program F → ∃ k, ∀ s p x y t,
    R s (e.pack k p) x y t ↔ Action F p s x y t

end HarnessLisp.DataFlow
