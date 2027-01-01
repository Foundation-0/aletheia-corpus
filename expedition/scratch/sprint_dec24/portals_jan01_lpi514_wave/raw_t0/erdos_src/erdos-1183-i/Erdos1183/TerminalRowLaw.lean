import Erdos1183.TerminalBoundSquare
import Erdos1183.TerminalCapBill
import Erdos1183.TreeClockSeed

/-! Stochastic inputs on the absolute supports of address tests. -/

namespace Erdos1183.Terminal.Run
open Finset Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree.Compare.Clock
open scoped Classical
noncomputable section

def rowExponent (D n : ℕ) := (D+256)*(lg n+1)
def rowLimit (n : ℕ) := 2^(16*idx n)
def rowTrial (n : ℕ) := Layout.trialCost (cost (idx n+2)) (idx n+2)
def rowPool (n : ℕ) := Layout.poolCost (cost (idx n+2)) (idx n+2)

def fullRead (P : World) (l : ℕ) := P.book.W P.top (exacted (epoch P.B l))
def seedRead (P : World) (n : ℕ) := P.book.W P.top (seedExact P.B (idx n))

structure RowLaw {Ω : Type*} [Fintype Ω] (μ : Law Ω) (B : Set Ω) (X : Ω → Finset ℕ)
    (P : World) (S A : Finset ℕ) (n l D : ℕ) : Prop where
  mixed : Samples μ B X A (Anchor.fair P l) (fullRead P l) (epoch P.B l) (rowLimit n)
  anchors : ∀ i, l ≤ i → i ≤ idx n+3 → AnchorQuote μ B X P S A i (rowExponent D n) 32
  seed : ∀ w, Only μ B X (seedRead P n) A w
    (Real.exp (-(finalRate (budget (seedEpoch P.B (idx n))) (seedEpoch P.B (idx n))/8) * w))

end
end Erdos1183.Terminal.Run
