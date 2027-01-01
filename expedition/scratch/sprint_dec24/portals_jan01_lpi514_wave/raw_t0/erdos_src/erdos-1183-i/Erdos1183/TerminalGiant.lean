import Erdos1183.TerminalGrid
import Erdos1183.TerminalMovers
import Erdos1183.TerminalHull
import Erdos1183.TerminalAnchor
import Erdos1183.TerminalPivot
import Erdos1183.TerminalPrimary

/-! A selected pair of attached rows. Heavy changes are one-sided,
and every pair of changing giants has a common comparable vertex.
All other properties are arithmetic conditions on the two rows. -/

namespace Erdos1183.Terminal.Giant

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {wt : α → ℕ} {G I J : Finset α} {e r m T A : ℕ} {ok : ℕ → Prop}

structure Side (wt : α → ℕ) where
  step : ℕ
  base : Finset α
  movers : Finset α
  cube : Cube wt step base movers

namespace Side

variable {p q : Side wt} {x y : α}

def points (p : Side wt) := row (weight wt p.base) p.step p.movers.card

omit [Fintype α] [DecidableEq α] in
theorem size (hp : 0 < p.step) : p.points.card = p.movers.card+1 := row_card hp

omit [Fintype α] [DecidableEq α] in
theorem attached (p : Side wt) (hr : r ≤ p.movers.card) :
    Attached wt p.step r (weight wt p.base) p.movers.card :=
  ⟨p.base,p.movers,p.cube,hr,rfl,rfl⟩

theorem cap (p : Side wt) (hc : RowBound (idealWeights wt) p.step A) : p.movers.card ≤ A :=
  hc (p.attached (Nat.zero_le _)).subset

omit [Fintype α] in
theorem disjoint_points (h : p.base ⊆ q.base) (hx : x ∈ q.base \ p.base)
    (hgap : p.movers.card*p.step < wt x) : Disjoint p.points q.points := by
  have he := weight_gain wt h (mem_sdiff.mp hx).2 (mem_sdiff.mp hx).1
  refine disjoint_left.mpr ?_
  intro z hz hw
  obtain ⟨n,hn,hn'⟩ := mem_row.mp hz
  obtain ⟨m,_,hm'⟩ := mem_row.mp hw
  have := Nat.mul_le_mul_right p.step hn
  omega

omit [Fintype α] [DecidableEq α] in
theorem below (p : Side wt) (hx : x ∈ p.base) (hy : y ∈ neighbors p.movers x) :
    x ≤ y := by
  obtain ⟨hy,h⟩ := mem_neighbors.mp hy
  exact h.resolve_left fun he => disjoint_left.mp p.cube.disj (p.cube.bottom he hx) hy

omit [Fintype α] [DecidableEq α] in
theorem above (p : Side wt) (hx : x ∉ p.base) (hy : y ∈ neighbors p.movers x) :
    y ≤ x := by
  obtain ⟨hy,h⟩ := mem_neighbors.mp hy
  rcases h with h | h
  · exact h
  · rcases h.eq_or_lt with h | h
    · exact h.ge
    · exact (hx (p.cube.base h hy)).elim

end Side

def Loose (wt : α → ℕ) (ok : ℕ → Prop) (r m T : ℕ) : Prop :=
  ∃ e G x, ok e ∧ Flat wt e G ∧ r ≤ G.card ∧ T < wt x ∧ (neighbors G x).card ≤ m

def Directed (wt : α → ℕ) (T : ℕ) (I J : Finset α) : Prop :=
  ∀ x, T < wt x → x ∈ I → x ∈ J

def Linked (wt : α → ℕ) (T : ℕ) (I J : Finset α) : Prop :=
  ∀ x, T < wt x → x ∈ J \ I → ∀ y, T < wt y → y ∈ J \ I →
    ∃ z, (z ≤ x ∨ x ≤ z) ∧ (z ≤ y ∨ y ≤ z)

structure Pair (wt : α → ℕ) (ok : ℕ → Prop) (r m T : ℕ) where
  p : Side wt
  q : Side wt
  left : ok p.step
  right : ok q.step
  long₁ : r ≤ p.movers.card + m
  long₂ : r ≤ q.movers.card + m
  union : 2*r ≤ (p.points ∪ q.points).card + m
  directed : Directed wt T p.base q.base
  linked : Linked wt T p.base q.base

omit [Fintype α] in
theorem linked_pivot {x : α} (h : ∀ y ∈ J \ I, x ≤ y ∨ y ≤ x) : Linked wt T I J :=
  fun y _ hy z _ hz => ⟨x,h y hy,h z hz⟩

theorem loose_pair (h : Loose wt ok r m T)
    (ho : ∀ e, ok e → 0 < e)
    (hc : ∀ e, ok e → RowBound (idealWeights wt) e A)
    (ht : ∀ e, ok e → A*e ≤ T) : Nonempty (Pair wt ok r m T) := by
  obtain ⟨e,G,x,he,hg,hr,hx,hm⟩ := h
  have hbase := pivot_cube hg x
  obtain ⟨h0,h1⟩ := hbase.switch x
  let p : Side wt := ⟨e,pivot G x,G,hbase⟩
  let q₀ : Side wt := ⟨e,before x (pivot G x),G \ neighbors G x,h0⟩
  let q₁ : Side wt := ⟨e,insert x (before x (pivot G x)),G \ neighbors G x,h1⟩
  have hg' : r ≤ (G \ neighbors G x).card + m := by
    have := card_sdiff_add_card_eq_card (show neighbors G x ⊆ G from filter_subset _ _)
    omega
  have hgap : ∀ q : Side wt, q.step = e → q.movers.card*q.step < wt x := by
    intro q hq
    have hh : ok q.step := hq.symm ▸ he
    exact (Nat.mul_le_mul_right q.step (q.cap (hc _ hh))).trans_lt ((ht _ hh).trans_lt hx)
  by_cases hmem : x ∈ pivot G x
  · obtain ⟨hsub,hdiff,hx'⟩ := under_move hg hmem
    have hd : p.base \ q₀.base = under G x := hdiff
    have hdis : Disjoint q₀.points p.points :=
      Side.disjoint_points hsub (hd.symm ▸ hx') (hgap q₀ rfl)
    refine ⟨q₀,p,he,he,hg',hr.trans (Nat.le_add_right _ m),?_,fun _ _ hx => hsub hx,
      linked_pivot (x := x) ?_⟩
    · rw [card_union_of_disjoint hdis,Side.size (p := q₀) (ho e he),Side.size (p := p) (ho e he)]
      change 2*r ≤ (G \ neighbors G x).card+1+(G.card+1)+m
      omega
    · intro y hy
      rw [hd] at hy
      exact Or.inl (mem_under.mp hy).2
  · obtain ⟨hsub,hdiff,hx'⟩ := over_move hg hmem
    have hd : q₁.base \ p.base = over G x := hdiff
    have hdis : Disjoint p.points q₁.points :=
      Side.disjoint_points hsub (hd.symm ▸ hx') (hgap p rfl)
    refine ⟨p,q₁,he,he,hr.trans (Nat.le_add_right _ m),hg',?_,fun _ _ hx => hsub hx,
      linked_pivot (x := x) ?_⟩
    · rw [card_union_of_disjoint hdis,Side.size (p := p) (ho e he),Side.size (p := q₁) (ho e he)]
      change 2*r ≤ G.card+1+((G \ neighbors G x).card+1)+m
      omega
    · intro y hy
      rw [hd] at hy
      rcases mem_over.mp hy with rfl | h
      · exact Or.inl le_rfl
      · exact Or.inr h.1.le

end Erdos1183.Terminal.Giant
