import Erdos1183.TreePolicy
import Erdos1183.TreeFar

/-! Every positive transition records exactly one physical child.
The grandchild contraction and the record of the crossing parent
are valid along all positive paths, including stopped states. -/

namespace Erdos1183.Tree.Board.Policy
open Finset
open scoped Classical BigOperators

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {v u y : R.Vertex}
    {D : Flow R.Vertex} {T r : ℕ} (p : R.Policy)

theorem dense : p.graph.DenseIndices := by
  intro v hv
  let s := (p.step v hv).band
  change s.n ≤ 7*(s.n/4)
  have := s.many
  omega

theorem edge (he : D.edge = p.graph.edge) (hu : 0 < D.edge v u) :
    ¬R.Closed v.val ∧ ∃ s : R.Live v.val,
      ∃ o k, ∃ U ∈ s.site.proposed.chosen o k, u.val = v.val.child R.wt U := by
  rw [he] at hu
  have h := p.graph.live hu
  obtain ⟨o,ho,k,hk,U,ht,heq⟩ := p.graph.witness hu h
  refine ⟨h,(p.choose v h).live,o,k,U,?_,?_⟩
  · exact ((p.choose v h).live.site.chosen ht).1
  · rw [← heq]
    exact p.label_eq v h ht

theorem contraction (he : D.edge = p.graph.edge) (hu : 0 < D.edge v u) :
    u.val.P.length R.wt ^16 ≤ v.val.P.length R.wt := by
  obtain ⟨_,s,o,k,U,hU,h⟩ := p.edge he hu
  rw [h]
  exact s.contracts hU

theorem history_step (he : D.edge = p.graph.edge) (hu : 0 < D.edge v u) :
    u.val.history = insert v.val.P v.val.history ∧ u.val.old = v.val.P.shifts R.wt := by
  obtain ⟨_,s,o,k,U,hU,h⟩ := p.edge he hu
  rw [h]
  exact ⟨rfl,rfl⟩

theorem history (he : D.edge = p.graph.edge) (hu : 0 < D.edge v u) (hy : D.Below u y) :
    v.val.P ∈ y.val.history := by
  induction hy with
  | refl => rw [(p.history_step he hu).1];exact mem_insert_self _ _
  | tail _ h ih => rw [(p.history_step he h).1];exact mem_insert_of_mem ih

theorem short_closed (he : D.edge = p.graph.edge) (T : ℕ) :
    D.Closed (p.graph.short T) := by
  intro v u hv hu
  exact (Nat.le_self_pow (by decide : 16 ≠ 0) _).trans_lt
    ((p.contraction he hu).trans_lt hv)

theorem narrow (he : D.edge = p.graph.edge) (ht : T ≤ r^16)
    (hu : p.graph.short T u) (hy : 0 < D.edge u y) :
    y.val.P.length R.wt ≤ r := by
  by_contra! h
  exact (not_lt_of_ge (ht.trans (Nat.pow_le_pow_left h.le 16)))
    ((p.contraction he hy).trans_lt hu)

def crossing (D : Flow R.Vertex) (T : ℕ) (v : R.Vertex) : Prop :=
  ∃ u, 0 < D.edge v u ∧ p.graph.short T u

def blank (T : ℕ) : Tests T where
  radius := 0
  local_radius := Nat.zero_le _
  names := fun _ => ∅
  tight := fun _ _ _ => False
  relaxed := fun _ _ _ => False
  near := fun _ _ _ h => False.elim h

theorem empty_panel (ht : 0 < T) (h : ¬p.crossing D T v) (cost : R.Vertex → ℝ) :
    p.graph.Panel D v cost (blank T) (Fintype.card ↥v.val.P.active) 0 0 0 := by
  refine ⟨ht,fun _ _ => card_le_univ _,le_refl _,le_refl _,?_,?_,?_,?_⟩
  · exact ⟨le_refl _,fun _ _ => by simp [blank],fun _ _ _ hy => by simp [blank] at hy⟩
  · exact fun u hu hs => False.elim (h ⟨u,hu,hs⟩)
  · exact fun u hu hs => False.elim (h ⟨u,hu,hs⟩)
  · exact fun u hu hs => False.elim (h ⟨u,hu,hs⟩)

end Erdos1183.Tree.Board.Policy

