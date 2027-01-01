import Erdos1183.TerminalSharedQuote
import Erdos1183.TreeClockProof

/-! The three forms of quick tests on a monochromatic region.
The site set X carries the colour already. -/

namespace Erdos1183.Terminal.Run
open Finset Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock
open scoped Classical
noncomputable section

inductive Flavor
  | mixed
  | anchor
  | seed
  deriving DecidableEq

instance : Fintype Flavor := ⟨{.mixed,.anchor,.seed},by intro x;cases x <;> simp⟩

def ValidFlavor (P : World) (C : ℕ) (f : Flavor) (i n : ℕ) :=
  match f with
  | .mixed => i = idx n-C
  | .anchor => idx n-C ≤ i ∧ i ≤ idx n+3
  | .seed => i = seedEpoch P.B (idx n)

variable {B : ℕ} {F : Dyadic.Profile B}

def Crowds (P : World) (l i n : ℕ) (X : Finset ℕ) :=
  ∀ v : RunRow, 0 < v.gaps → v.gaps ≤ n^2 → v.step ≤ n^2 → P.book.Band i v.step →
    Anchor.noCrowd (Anchor.fair P l) v v.step (Anchor.quota i v) X

def Plots (A : Tree.Compare.Clock.Setup F) (P : World) (l n : ℕ) (X : Finset ℕ) :=
  ∀ d > 0, Conic.GridThin (fullRead P l) X d (lg n / A.light.A / 128) (uAt n) ∧
    Conic.GridThin (fullRead P l) X d (lg n / A.heavy.A / 128) (uAt n)

def Lines (A : Tree.Compare.Clock.Setup F) (P : World) (l n : ℕ) (X : Finset ℕ) :=
  ∃ t : A.Moment P.H n (epoch P.B l),
    Tree.Compare.Clock.Setup.Rows (r := Address.root 0 n) t P.kit P.top X

def TinyFree (A : Tree.Compare.Clock.Setup F) (n : ℕ) (X : Finset ℕ) :=
  Many.SmallFree X (2*(lg n/A.heavy.A)) (2^(A.lower n))

def upper (N n : ℕ) := max (idx n+3) (idx (N+1))

def Bad (A : Tree.Compare.Clock.Setup F) (P : World) (S : Finset ℕ) (N C : ℕ) (_b : Bool)
    (f : Flavor) (i n : ℕ) (X : Finset ℕ) :=
  let l := idx n-C
  let legal := Anchor.Guarded P S X l (upper N n)
  match f with
  | .anchor => legal ∧ ¬ Crowds P l i n X
  | .seed => ¬ Plots A P l n X
  | .mixed => legal ∧ TinyFree A n X ∧ Plots A P l n X ∧
      (∀ j, l ≤ j → j ≤ idx n+3 → Crowds P l j n X) ∧ ¬ Lines A P l n X

end
end Erdos1183.Terminal.Run
