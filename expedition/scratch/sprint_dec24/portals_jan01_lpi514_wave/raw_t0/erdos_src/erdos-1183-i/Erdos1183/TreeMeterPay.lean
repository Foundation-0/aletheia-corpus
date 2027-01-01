import Erdos1183.TreeMeterRoot
import Erdos1183.TreeFees

/-! Release at the first crossing of the fixed threshold. Every
descendant's marked points use rounded weights from the same list. -/

namespace Erdos1183.Tree.Sweep.Meter
open Finset Segment Terminal.Giant
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {M : ℤ} {V : Erdos1183.Angle.Channel M}
    (U : Meter V) (p : R.Policy) {D : Flow R.Vertex} {w : R.Vertex}

def bill :=
  Network.factor (U.J+1) U.a ((U.J*(U.J+2):ℕ):ℝ) (((U.J*(U.J+2):ℕ):ℝ)/U.Z)

theorem bill_nn : 0 ≤ U.bill := by
  unfold bill Network.factor
  positivity

theorem panel (he : D.edge = p.graph.edge) (hc : Cap ↥w.val.P.active U.J) :
    p.graph.PartialPanel D w (fun y : R.Vertex => U.price y.val.P R.wt)
      (U.grid w.val.P R.wt) U.J U.a ((U.J*(U.J+2):ℕ):ℝ) (((U.J*(U.J+2):ℕ):ℝ)/U.Z) := by
  refine ⟨Threshold.pos V,hc,Nat.cast_nonneg _,Nat.cast_nonneg _,?_,?_,?_⟩
  · exact U.cash.sparse (fun j _ => w.val.P.bins_count R.wt _ _ _ j)
  · exact fun _ _ hs _ hy => p.narrow he U.span hs hy
  · exact fun _ _ _ _ _ _ B => U.covered B R.pos

theorem release (he : D.edge = p.graph.edge) (hc : Cap ↥w.val.P.active U.J)
    (hw : ¬p.graph.short (Threshold.cutoff V) w) (hD : D.Acyclic) :
    hD.release (p.graph.short (Threshold.cutoff V)) (fun y : R.Vertex => U.price y.val.P R.wt) w ≤
      U.bill * p.graph.n w :=
  (U.panel p he hc).bound p.dense he R.pos hw hD

end
end Erdos1183.Tree.Sweep.Meter
