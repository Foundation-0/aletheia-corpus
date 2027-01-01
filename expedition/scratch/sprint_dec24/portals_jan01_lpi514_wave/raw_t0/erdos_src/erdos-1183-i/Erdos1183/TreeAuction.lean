import Erdos1183.TreeDeal
import Erdos1183.TreeFinish

/-! Density and release for the slot charges. A node that actually
claims a payment is stopped, so the first crossing and all deeper
crossings use its whole length as their base price. -/

namespace Erdos1183.Tree.Remote
open Finset Segment Erdos1183.Angle Terminal Terminal.Giant Incoming Slot
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P : Node α} {wt : α → ℕ} {M : ℤ} {V : Channel M}
    {H A Q Y G Z : ℕ} {a : ℝ} {f : Focus V Y H (A+1)}

def load (H A G Z : ℕ) := 144*Z*(G*(A+2))^2*((2*H+1)*(G+1))*H

structure RateCard (f : Focus V Y H (A+1)) (G Z : ℕ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  pos : 0 < Z
  density : (load H A G Z:ℤ)*Y*V.B ≤ radix V.p
  span : Threshold.cutoff V ≤ V.D^16

theorem RateCard.sparse (h : RateCard f G Z a) (P : Node α) (wt : α → ℕ) (Q : ℕ) :
    (course P wt Q G f).tests.Sparse (axis (P.subwt wt) (Threshold.cutoff V))
      (G*(A+2):ℕ) (1/Z) := by
  apply (course P wt Q G f).sparse h.pos (fun j _ => P.bins_count wt _ _ _ _)
  intro j _
  let X := P.knownAt wt (Threshold.cutoff V) A G j
  have hb : ((course P wt Q G f).aux j).card ≤ (2*H+1)*(G+1) :=
    (extra_card H Q X).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (P.known_count _ _ _ _ _) _))
  have ht : (144:ℤ)*Z*(G*(A+2):ℕ)^2*((course P wt Q G f).aux j).card*H ≤ load H A G Z := by
    unfold load
    exact_mod_cast Nat.mul_le_mul_right H (Nat.mul_le_mul_left (144*Z*(G*(A+2))^2) hb)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (Int.natCast_nonneg _))
    V.control.bpos.le).trans h.density

variable {R : Board α β κ Ω ι}
    {e₀ : ℕ → ℕ} {L : ℕ} {x : ℕ → ℕ → ℝ} {v : Stage α}

theorem close (hg : R.Gate e₀ L x) (h : (v.P.score:ℝ) ≤ R.cross v) : R.Closed v := by
  have hk : 0 ≤ R.rate := le_trans (by positivity) hg.large
  have he : 0 ≤ v.P.cost R.wt R.fee := by
    rw [hg.price]
    exact Node.cost_nn _ _ (Defect.nonneg hg.nonneg _)
  exact h.trans (le_add_of_nonneg_right (by positivity))

def asks (R : Board α β κ Ω ι) (Q G : ℕ) (a : ℝ) (f : Focus V Y H (A+1)) (v : R.Vertex) :=
  claim v.val.P R.wt Q G a f

def bill (A G Z : ℕ) (a : ℝ) :=
  Network.factor (A+1) a (G*(A+2):ℕ) (1/Z)

theorem bill_nn (A G Z : ℕ) (ha : 0 ≤ a) : 0 ≤ bill A G Z a := by
  unfold bill Network.factor
  positivity



theorem RateCard.panel (h : RateCard f G Z a) (hg : R.Gate e₀ L x)
    (p : R.Policy) {D : Flow R.Vertex} {w : R.Vertex} (he : D.edge = p.graph.edge)
    (hc : Cap ↥w.val.P.active A)
    (hz : ∀ u : R.Vertex, asks R Q G a f u ≤ R.cross u.val) :
    p.graph.FullPanel D w (asks R Q G a f) (course w.val.P R.wt Q G f).tests A
      a (G*(A+2):ℕ) (1/Z) := by
  refine ⟨V.pos.trans_le (Threshold.lower V),hc,h.nn,by positivity,h.sparse _ _ _,?_,?_⟩
  · exact fun u _ hs y hy => p.narrow he h.span hs hy
  intro u _ _ y _ U B
  by_cases hm : Tender y.val.P R.wt Q G a f
  · have ht := hz y
    unfold asks at ht
    rw [claimed hm] at ht
    have hs : p.graph.stop y := close hg ht
    rw [Flow.price,ite_eq_left hs,asks,claimed hm]
    exact hm.backs _ _ B
  · rw [asks,claim,ite_eq_right hm]
    exact Node.Backed.zero _ _ _ _

theorem RateCard.release (h : RateCard f G Z a) (hg : R.Gate e₀ L x)
    (p : R.Policy) {D : Flow R.Vertex} {w : R.Vertex} (he : D.edge = p.graph.edge)
    (hc : Cap ↥w.val.P.active A)
    (hz : ∀ u : R.Vertex, asks R Q G a f u ≤ R.cross u.val)
    (hw : ¬p.graph.short (Threshold.cutoff V) w) (hD : D.Acyclic) :
    hD.release (p.graph.short (Threshold.cutoff V)) (asks R Q G a f) w ≤
      bill A G Z a * p.graph.n w :=
  (h.panel hg p he hc hz).bound p.dense he R.pos hw hD

end
end Erdos1183.Tree.Remote

