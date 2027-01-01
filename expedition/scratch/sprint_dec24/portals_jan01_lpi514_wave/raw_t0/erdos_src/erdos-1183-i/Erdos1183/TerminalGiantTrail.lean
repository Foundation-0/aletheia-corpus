import Erdos1183.TerminalOverlapIndex
import Erdos1183.TerminalGiantObserved

/-! The two scalar prefix requirements in bounded_overlap follow
from the same original cuts used in RUN. For the correction we
ignore the reference contribution of every giant, whether present
in the measured ideal or not. -/

namespace Erdos1183.Terminal.Giant
open Finset Run
open scoped Classical

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {J : Tree.Extension α}
variable {u v s t H M L T a z ε h p g q : ℕ}

structure Band (J : Tree.Extension α) (wt : α → ℕ) (H M s u v : ℕ) : Prop
    extends Run.Stable J wt H M u v where
  label : index J wt H M v = s

theorem Band.before {b : ℕ} (h₁ : Band J wt H M s u v) (h₂ : Band J wt H M b t a)
    (hne : s ≠ b) (hv : v < a) : v < t := by
  by_contra! hn
  have hs := h₁.label
  have hb := h₂.label
  have he := h₂.same
  have h1 := index_mono J wt H M hv.le
  have h2 := index_mono J wt H M hn
  omega

noncomputable def trail (J : Tree.Extension α) (β : Type*) (v : ℕ) :=
  liftBlock (J.J v) β

omit [Fintype β] [PartialOrder β] in
theorem trail_sub {u v : ℕ} :
    trail J β v \ trail J β u ⊆ liftBlock (J.J v \ J.J u) β := by
  rintro (x|x) hx
  · obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact inl_mem_disjSum.mpr (mem_sdiff.mpr ⟨inl_mem_disjSum.mp hx,
      fun hh => hn (inl_mem_disjSum.mpr hh)⟩)
  · exact (notMem_empty _ (inr_mem_disjSum.mp (mem_sdiff.mp hx).1)).elim

variable {G : Finset (α ⊕ β)}

omit [Fintype β] [PartialOrder β] in
theorem trail_upper (hs : Run.Stable J wt H M u v) (hm : 0 < M) :
    weight (combined wt cw) (trail J β v \ G) ≤
      weight (combined wt cw) (trail J β u \ G) + M := by
  let X := trail J β u \ G
  let Y := trail J β v \ G
  have hsub : Y \ X ⊆ liftBlock (J.J v \ J.J u) β := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hx,hg⟩ := mem_sdiff.mp hx
    exact trail_sub (mem_sdiff.mpr ⟨hx,fun h => hn (mem_sdiff.mpr ⟨h,hg⟩)⟩)
  have hh := weight_mono (combined wt cw) hsub
  rw [lift_weight] at hh
  have h1 := hh.trans_lt (stable_span hs hm)
  have h2 := weight_mono (combined wt cw) (show X ∩ Y ⊆ X from inter_subset_left)
  have h3 := split_weight (combined wt cw) Y X
  change weight (combined wt cw) Y ≤ weight (combined wt cw) X + M
  omega

omit [PartialOrder β] in
theorem trail_lower (hs : Run.Stable J wt H M u v) (ht : H ≤ T) (hv : v ≤ t) :
    let G := Tree.heavy (combined wt cw) T
    weight (combined wt cw) (trail J β u \ G) + weight wt (light J u v) ≤
      weight (combined wt cw) (trail J β t \ G) := by
  let G := Tree.heavy (combined wt cw) T
  let X := trail J β u \ G
  let Y := trail J β t \ G
  let Z := liftBlock (light J u v) β
  have h1 : X ⊆ Y := sdiff_subset_sdiff (disjSum_mono (J.inc (hs.ordered.trans hv))
    Subset.rfl) Subset.rfl
  have h2 : Z ⊆ Y \ X := by
    rintro (x|x) hx
    · have hx := inl_mem_disjSum.mp hx
      have he := mem_sdiff.mp (mem_filter.mp hx).1
      have hn : Sum.inl x ∉ G := fun h =>
        (mem_filter.mp h).2.not_ge ((light_tiny hs x hx).trans ht)
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨inl_mem_disjSum.mpr (J.inc hv he.1),hn⟩,
        fun h => he.2 (inl_mem_disjSum.mp (mem_sdiff.mp h).1)⟩
    · exact (notMem_empty _ (inr_mem_disjSum.mp hx)).elim
  have hh := weight_mono (combined wt cw) h2
  have he : weight (combined wt cw) (Y \ X) + weight (combined wt cw) X =
      weight (combined wt cw) Y := sum_sdiff h1
  rw [show Z = liftBlock (light J u v) β from rfl,lift_weight] at hh
  change weight (combined wt cw) X + weight wt (light J u v) ≤ weight (combined wt cw) Y
  omega

end Erdos1183.Terminal.Giant
