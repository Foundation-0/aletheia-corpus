import Erdos1183.TreeTicket
import Erdos1183.TreeOuter

/-! A full payment depends only on the current weighted order and
one fixed slot. It uses no tree policy or knowledge of the crossing.
All eligible ancestors must honor the same claim. -/

namespace Erdos1183.Tree.Remote
open Finset Segment Erdos1183.Angle Terminal Terminal.Giant Incoming Slot
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P R : Node α} {wt : α → ℕ} {M : ℤ} {V : Channel M}
    {H A Q h b k Y G d r C F : ℕ} {a : ℝ} {f : Focus V Y H (A+1)}

structure Tender (R : Node α) (wt : α → ℕ) (Q G : ℕ) (a : ℝ)
    (f : Focus V Y H (A+1)) : Prop where
  evidence : Outer R wt V
  short : R.length wt < Threshold.cutoff V
  backs : ∀ P U, Bridge P R wt U (Threshold.cutoff V) A →
    R.Backed R.score a (R.length wt) (R.Throughout wt (marked P wt Q G f))

theorem Outer.tender (ho : Outer R wt V)
    (hw : ∀ x, 0 < wt x) (hg : R.copies ≤ G) (hn : R.length wt ≤ V.D)
    (hc : R.score * (R.copies:ℝ) ≤ a*R.length wt) : Tender R wt Q G a f :=
  ⟨ho,ho.short f.margin hn,fun _ _ B => ho.backed B hw hg hn hc⟩

theorem Connection.evidence (s : Connection R wt Q h b (k-r) k V Y) :
    Outer R wt V :=
  ⟨s.x,Node.mem_footprint.mpr ⟨_,s.first.trace,s.first.copy s.level⟩,
   s.y,Node.mem_footprint.mpr ⟨_,s.second.trace,s.second.copy s.level⟩,s.slow.toAlias⟩

theorem Connection.tender (s : Connection R wt Q h b (k-r) k V Y)
    (hw : ∀ x, 0 < wt x) (hg : (R.shifts wt).card ≤ G) (hb : 0 < b)
    (hr : Room R k Q h H (A+1)) (hc : R.copies ≤ 2^(k+1))
    (hp : price R wt C F r d) (ha : (token C F r d:ℝ) ≤ a) :
    Tender R wt Q G a f :=
  ⟨s.evidence,s.slow.short f.margin,fun _ _ B =>
    s.backed B hw hg hb hr (Nat.cast_nonneg _) (token_ok hp ha le_rfl) hc⟩

noncomputable def claim (R : Node α) (wt : α → ℕ) (Q G : ℕ) (a : ℝ)
    (f : Focus V Y H (A+1)) : ℝ :=
  if Tender R wt Q G a f then R.score else 0

theorem claimed (h : Tender R wt Q G a f) :
    claim R wt Q G a f = R.score := ite_eq_left h

theorem claim_nn (R : Node α) (wt : α → ℕ) (Q G : ℕ) (a : ℝ)
    (f : Focus V Y H (A+1)) : 0 ≤ claim R wt Q G a f := by
  unfold claim
  split <;> positivity

theorem free_over (hn : ¬R.length wt < Threshold.cutoff V) :
    claim R wt Q G a f = 0 :=
  ite_eq_right fun h => hn h.short

theorem free_root (hp : Parent P R wt) (hc : P.carry = ∅) (hn : P.length wt < Threshold.cutoff V) :
    claim R wt Q G a f = 0 :=
  ite_eq_right fun h => not_lt_of_ge (h.evidence.root hp hc) hn

end Erdos1183.Tree.Remote

