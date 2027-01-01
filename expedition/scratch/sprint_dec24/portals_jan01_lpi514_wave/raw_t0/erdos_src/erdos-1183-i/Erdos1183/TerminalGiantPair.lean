import Erdos1183.TerminalGiant
import Erdos1183.TerminalRows

/-! In the absence of a loose giant, each giant meets a strict
majority of every displayed row. A pair cannot have opposite
giant changes, since each direction uses a common mover. -/

namespace Erdos1183.Terminal.Giant

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {wt : α → ℕ} {r m T A : ℕ} {ok : ℕ → Prop}
variable {x y : α} {p q : Side wt}

omit [Fintype α] [DecidableEq α] in
theorem Side.crossing (h : ¬Loose wt ok r m T) (hm : A ≤ 2*m)
    (hp : ok p.step) (hr : r ≤ p.movers.card) (hc : p.movers.card ≤ A)
    (hx : T < wt x) (hy : T < wt y) :
    ∃ z, z ∈ neighbors p.movers x ∧ z ∈ neighbors p.movers y := by
  have hn : ∀ x, T < wt x → m < (neighbors p.movers x).card :=
    fun x hx => lt_of_not_ge fun h' => h ⟨_,_,x,hp,p.cube.flat,hr,hx,h'⟩
  have hX := hn x hx
  have hY := hn y hy
  have hsub : neighbors p.movers x ∪ neighbors p.movers y ⊆ p.movers :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hle := card_le_card hsub
  have he := card_union_add_card_inter (neighbors p.movers x) (neighbors p.movers y)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (neighbors p.movers x ∩ neighbors p.movers y).card by omega)
  exact ⟨z,mem_inter.mp hz⟩

omit [Fintype α] in
theorem Side.stable (h : ¬Loose wt ok r m T) (hm : A ≤ 2*m)
    (hp : ok p.step) (hr : r ≤ p.movers.card) (hc : p.movers.card ≤ A)
    (J : Finset α) : Linked wt T p.base J := by
  intro x hx _ y hy _
  obtain ⟨z,hx,hy⟩ := Side.crossing h hm hp hr hc hx hy
  exact ⟨z,(mem_neighbors.mp hx).2,(mem_neighbors.mp hy).2⟩

omit [Fintype α] [DecidableEq α] in
theorem Side.compare (h : ¬Loose wt ok r m T) (hm : A ≤ 2*m)
    (hp : ok p.step) (hr : r ≤ p.movers.card) (hc : p.movers.card ≤ A)
    (hx : T < wt x) (hy : T < wt y) (hi : x ∈ p.base) (hj : y ∉ p.base) :
    x ≤ y := by
  obtain ⟨z,hx,hy⟩ := Side.crossing h hm hp hr hc hx hy
  exact (p.below hi hx).trans (p.above hj hy)

omit [Fintype α] [DecidableEq α] in
theorem order_pair (h : ¬Loose wt ok r m T) (hm : A ≤ 2*m)
    (hp : ok p.step) (hr : r ≤ p.movers.card) (hc : p.movers.card ≤ A)
    (hq : ok q.step) (hr' : r ≤ q.movers.card) (hc' : q.movers.card ≤ A) :
    Directed wt T p.base q.base ∨ Directed wt T q.base p.base := by
  by_cases hd : Directed wt T p.base q.base
  · exact Or.inl hd
  unfold Directed at hd
  push Not at hd
  obtain ⟨x,hx,hi,hj⟩ := hd
  right
  intro y hy hj'
  by_contra hi'
  have hxy := Side.compare h hm hp hr hc hx hy hi hi'
  have hyx := Side.compare h hm hq hr' hc' hy hx hj' hj
  exact hi' ((le_antisymm hxy hyx) ▸ hi)

theorem select (h : Separated wt ok r) (hm : A ≤ 2*m)
    (ho : ∀ e, ok e → 0 < e)
    (hc : ∀ e, ok e → RowBound (idealWeights wt) e A)
    (ht : ∀ e, ok e → A*e ≤ T) : Nonempty (Pair wt ok r m T) := by
  by_cases hl : Loose wt ok r m T
  · exact loose_pair hl ho hc ht
  obtain ⟨e,_,_,d,_,_,he,hd,⟨I,G,hi,hr,rfl,rfl⟩,⟨J,F,hj,hr',rfl,rfl⟩,hint⟩ := h
  let p : Side wt := ⟨e,I,G,hi⟩
  let q : Side wt := ⟨d,J,F,hj⟩
  have hp : ok p.step := he
  have hq : ok q.step := hd
  have hc₁ := p.cap (hc _ hp)
  have hc₂ := q.cap (hc _ hq)
  change r ≤ p.movers.card at hr
  change r ≤ q.movers.card at hr'
  have hun : 2*r ≤ (p.points ∪ q.points).card + m := by
    have he := Side.size (p := p) (ho _ hp)
    have hd := Side.size (p := q) (ho _ hq)
    have hsum := card_union_add_card_inter p.points q.points
    change 2*(p.points ∩ q.points).card ≤ max p.movers.card q.movers.card + 2 at hint
    omega
  have h₁ := hr.trans (Nat.le_add_right _ m)
  have h₂ := hr'.trans (Nat.le_add_right _ m)
  rcases order_pair hl hm hp hr hc₁ hq hr' hc₂ with hh | hh
  · exact ⟨p,q,hp,hq,h₁,h₂,hun,hh,Side.stable hl hm hp hr hc₁ _⟩
  · rw [union_comm] at hun
    exact ⟨q,p,hq,hp,h₂,h₁,hun,hh,Side.stable hl hm hq hr' hc₂ _⟩

end Erdos1183.Terminal.Giant
