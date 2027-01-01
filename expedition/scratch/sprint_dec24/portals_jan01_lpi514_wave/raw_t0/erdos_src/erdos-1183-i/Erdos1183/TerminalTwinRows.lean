import Erdos1183.TerminalTwinPlace

/-! Two distant popular sums force disjoint physical rows.
Long angular exceptions can be read on either the physical
first coordinate or the common local coordinate. -/

namespace Erdos1183.Terminal.Giant
open Finset Run
open scoped Classical
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key} {i : ι}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {I : Finset α}
variable {J : Tree.Extension α} {σ : Scope} {ok : ℕ → Prop}
variable {s P t l j a r u v d x z w : ℕ}

namespace Twin

variable (T : Twin σ cw P)

def delta := T.hi - T.lo

structure Shared (σ : Scope) (J : Tree.Extension α) (wt : α → ℕ) (cw : β → ℕ)
    {P : ℕ} (T : Twin σ cw P) (U : Angle.Frame ι M key)
    (a d s : ℕ) (i : ι) (x z w : ℕ) : Prop where
  lit : Lit σ J wt cw a σ.H s z
  signal : Signal U d i z w
  inside : a ≤ x ∧ x ≤ a+weight wt univ
  near₁ : x+T.lo ≤ z ∧ z ≤ x+T.lo+σ.E
  near₂ : x+T.hi ≤ w ∧ w ≤ x+T.hi+σ.E

variable {T}

theorem close (h : x+T.lo ≤ z ∧ z ≤ x+T.lo+σ.E)
    (h' : x+T.hi ≤ w ∧ w ≤ x+T.hi+σ.E) :
    Close T.delta σ.E z w := by
  have := T.apart
  unfold Close delta
  omega

variable (p : Sided σ wt cw I u v ok r T.lo) (q : Sided σ wt cw I u v ok r T.hi)
variable (hb : Suitable σ wt β) (hs : Band J wt σ.H σ.M s u v)
variable (hg : ∀ e, ok e → Legal (combined wt cw) σ.T σ.h σ.p e)
include hb hs hg

theorem rows (ho : ∀ e, ok e → 0 < e) (a : ℕ) :
    2*r ≤ ((p.display J a).sites 0 ∪ (q.display J a).sites 0).card := by
  have hdis : Disjoint ((p.display J a).sites 0) ((q.display J a).sites 0) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨t,ht,hx⟩ := RunRow.mem_sites.mp hx
    obtain ⟨l,hl,hy⟩ := RunRow.mem_sites.mp hy
    change Angle.point (p.display J a) 0 t = x at hx
    change Angle.point (q.display J a) 0 l = x at hy
    have h1 := (p.temporal hb hs hg ht a 0).2
    have h2 := (q.temporal hb hs hg hl a 0).1
    have := T.apart
    omega
  rw [card_union_of_disjoint hdis]
  unfold RunRow.sites Sided.display Side.display
  dsimp
  rw [row_card (ho _ p.chosen),row_card (ho _ q.chosen)]
  have := p.long
  have := q.long
  omega

theorem shared (hpos : ∀ x, 0 < wt x)
    (hl : σ.L ≤ weight wt (light J u v))
    (he : (σ.E:ℤ) ≤ 3*M^2*(d:ℤ))
    (ho : ((t,l),i) ∈ Angle.nominees U (p.display J a) (q.display J a) (2*σ.h) d)
    (hj : j ∈ Angle.long U (p.display J a) (q.display J a) d (weight wt (light J u v)) t l i) :
    Shared σ J wt cw T U a d s i (place J wt cw I u v σ.T a j)
      (Angle.point (p.display J a) j t) (Angle.point (q.display J a) j l) := by
  obtain ⟨ht,ht',hl',hl'',-⟩ := nominated ho
  have hclose := close (T := T) (p.temporal hb hs hg ht' a 0) (q.temporal hb hs hg hl'' a 0)
  have hj' : j ≤ weight wt (light J u v) :=
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
  refine ⟨?_,signal_of_long ht' hl'' hj (forward ho he hclose),place_inside hs hj',
    p.temporal hb hs hg ht' a j, q.temporal hb hs hg hl'' a j⟩
  refine ⟨u,v,hs,hl,interval_observed (clock_patch J hs.ordered hs.bound)
    (constant_clock hs.toStable σ.light) (persistent hs.ordered le_rfl hs.bound) p.row
    (hg _ p.chosen) ht ht' ?_ ?_ ?_⟩
  · rintro (y|y) hy
    · exact hpos y
    · exact (notMem_empty _ (inr_mem_disjSum.mp hy)).elim
  · rintro (y|y) hy
    · exact light_tiny hs.toStable _ (inl_mem_disjSum.mp hy)
    · exact (notMem_empty _ (inr_mem_disjSum.mp hy)).elim
  · rwa [lift_weight]

end Twin
end
end Erdos1183.Terminal.Giant
