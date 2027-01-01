import Erdos1183.TreeFinish
import Erdos1183.TreePending

/-! Combine independently estimated slot families in one settlement.
Each family can use its own numerical scale, price and estimates. -/

namespace Erdos1183.Tree.Board
open Finset Address Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {K H : ℝ} {v : Stage α}
    {e₀ : ℕ → ℕ} {L : ℕ} {x : ℕ → ℕ → ℝ}

theorem Reached.parent (hv : R.Reached v) :
    Parent (Node.root α R.offset) v.P R.wt := by
  induction hv with
  | start => exact Parent.refl _ _
  | down hv _ s ht _ ih =>
    exact ih.trans (Parent.child hv.separated (s.site.q.fine.initial_spec ht).2.1 R.wt)

def Overlap (c L T n : ℕ) := L ≤ n ∧ T ≤ n ∧ volume (units (Nat.log 2 n) c) < T

theorem Policy.overlap (p : R.Policy) {D : Flow R.Vertex} {T : ℕ} {u : R.Vertex}
    (hg : R.Gate e₀ L x) (he : D.edge = p.graph.edge)
    (hn : ¬p.graph.short T u) (hc : p.crossing D T u) :
    R.Pending e₀ L u.val ∧ Overlap R.F.c L T (u.val.P.length R.wt) := by
  obtain ⟨w,hw,hs⟩ := hc
  obtain ⟨h,s,o,k,U,ht,hv⟩ := p.edge he hw
  have h' := hg.pending u.property h
  refine ⟨h',h'.big,not_lt.mp hn,?_⟩
  change w.val.P.length R.wt < T at hs
  rw [hv] at hs
  exact (s.site.proposed_length ht).1.trans_lt hs

structure Portion (p : R.Policy) (K : ℝ) (x : Stage α → ℝ) where
  Index : Type
  I : Finset Index
  level : Index → ℕ
  cost : Index → R.Vertex → ℝ
  allowance : Index → R.Vertex → ℝ
  nonneg : 0 ≤ K
  positive : ∀ i ∈ I, 0 < level i
  small : ∀ i ∈ I, level i ≤ weight R.wt univ + 1
  below : ∀ i ∈ I, ∀ v, ¬p.graph.short (level i) v → cost i v = 0
  pay : ∀ v : R.Vertex, x v.val ≤ ∑ i ∈ I, cost i v
  prices : ∀ i ∈ I, ∀ v, 0 ≤ allowance i v
  bill : ∀ v, (∑ i ∈ I, allowance i v) ≤ K * p.graph.r v
  panels : ∀ D : Flow R.Vertex, D.root = R.root → D.edge = p.graph.edge →
    ∀ i ∈ I, ∀ v, ¬p.graph.short (level i) v → p.crossing D (level i) v →
      ∀ h : D.Acyclic, h.release (p.graph.short (level i)) (cost i) v ≤
        allowance i v * p.graph.n v

namespace Portion
variable {p : R.Policy} {d e : Stage α → ℝ}

def combine (s : Portion p K d) (t : Portion p H e) :
    Portion p (K+H) (fun v => d v + e v) where
  Index := s.Index ⊕ t.Index
  I := s.I.disjSum t.I
  level := Sum.elim s.level t.level
  cost := Sum.elim s.cost t.cost
  allowance := Sum.elim s.allowance t.allowance
  nonneg := add_nonneg s.nonneg t.nonneg
  positive := by
    intro i hi
    rcases mem_disjSum.mp hi with ⟨j,h,rfl⟩|⟨j,h,rfl⟩
    · exact s.positive j h
    · exact t.positive j h
  small := by
    intro i hi
    rcases mem_disjSum.mp hi with ⟨j,h,rfl⟩|⟨j,h,rfl⟩
    · exact s.small j h
    · exact t.small j h
  below := by
    intro i hi
    rcases mem_disjSum.mp hi with ⟨j,h,rfl⟩|⟨j,h,rfl⟩
    · exact s.below j h
    · exact t.below j h
  pay := by
    intro v
    rw [sum_disjSum]
    exact add_le_add (s.pay v) (t.pay v)
  prices := by
    intro i hi
    rcases mem_disjSum.mp hi with ⟨j,h,rfl⟩|⟨j,h,rfl⟩
    · exact s.prices j h
    · exact t.prices j h
  bill := by
    intro v
    rw [sum_disjSum,add_mul]
    exact add_le_add (s.bill v) (t.bill v)
  panels := by
    intro D hr he i hi
    rcases mem_disjSum.mp hi with ⟨j,h,rfl⟩|⟨j,h,rfl⟩
    · exact s.panels D hr he j h
    · exact t.panels D hr he j h

def finish (s : Portion p K d) (he : ∀ v, R.cross v ≤ d v) :
    Settlement p K :=
  ⟨s.Index,s.I,s.level,s.cost,s.allowance,s.nonneg,s.positive,s.small,s.below,
    fun v => (he v.val).trans (s.pay v),s.prices,s.bill,s.panels⟩

end Portion
end
end Erdos1183.Tree.Board

