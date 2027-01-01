import Erdos1183.TerminalScale
import Erdos1183.TerminalBoxBounds
import Erdos1183.TerminalOffer
import Erdos1183.WorldTrial

/-! Common reserve assumptions. All depend on the local length and
the fixed setup constants alone. -/

namespace Erdos1183.World
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open Terminal Terminal.Run
open scoped Classical
noncomputable section

variable {B H τ D C n i : ℕ} {F : Profile B} {A : Tree.Compare.Clock.Setup F}

structure RowRoom (A : Tree.Compare.Clock.Setup F) (D C H τ n : ℕ) : Prop where
  cal : Calibrated A D C
  large : 32 ≤ n
  len : 2^70 ≤ lead A n
  early : τ < idx n-C
  active : H ≤ idx n-C
  later : C+8 ≤ idx n
  slow : 1024*(wAt n+1) ≤ lead A n
  trial : 1024*(rowTrial n+1) ≤ lead A n
  square : sqBits n*(2*A.k+1)+bill D (F.c+3) n+1 ≤ A.k*A.k*(lead A n/4)
  cap : A.k*A.k*(lead A n/4) ≤ rowLimit n
  reserved : bill D (F.c+3) n ≤ Run.volume n
  ready : Run.volume n ≤ 2^wAt n
  fit : Run.volume n ≤ n
  codes : Bits (Run.volume n) (rowBits n)
  key : Bits A.k (rowBits n)
  period : Bits (boxPeriod A.k) (rowBits n)
  light : A.light.B ≤ lg n
  heavy : A.heavy.B ≤ lg n
  size : 256 ≤ 2^wAt n
  enough : back (idx n+2)+1 ≤ costLog (idx n+2)
  width : ∀ z : Kit H, n^2 < z.book.D (idx n+2)
  start : ∀ z : Kit H, 2^wAt n*(2^wAt n*z.book.D (idx n-C)) ≤ 2^(A.lower n)
  room : Bits (Run.volume n) (stretch (idx n-C)/256)
  mask : ∀ i, idx n-C ≤ i → i ≤ idx n+3 →
    Reach i (Run.volume n) ∧ 64*wAt n ≤ stretch i ∧ 64*wAt n ≤ budget i/128 ∧
    Kit.defect i ≤ lead A n/1024
  gain : gainFits (epoch τ (idx n-C)) (increment A n) (rowTrial n+32*wAt n+32)

end
end Erdos1183.World
