import Erdos1183.TerminalShortRank
import Erdos1183.TerminalShortWidth
import Erdos1183.TreePadded

/-! The padding already used for SHAPE supplies the rectangle
estimate on the whole horizontal support of one accepted row. -/

namespace Erdos1183.Terminal
open Finset _root_.Erdos1183.Tree
open scoped Classical

variable {α : Type} [PartialOrder α] [Fintype α] [DecidableEq α]
    {β : Type*} [PartialOrder β] [Fintype β] [DecidableEq β]
variable {wt : α → ℕ} {Q : Node α} {u : β → ℕ} {Y : Finset β} {v : RunRow}
    {d K p D E : ℕ}

omit [Fintype β] [DecidableEq β] in
theorem SparseAnti.larger (h : SparseAnti u p D) (he : D ≤ E) : SparseAnti u p E :=
  fun X ha hx => (h X ha hx).trans (Nat.pow_le_pow_right (by decide) he)

theorem AllStarts.rect_cap (hs : AllStarts (Q.places wt) u Y v)
    (ht : Remote.Padded Q wt d K) (hd : weight u Y ≤ d)
    (hp : ∀ x, 0 < u x) (hw : WidthLE ↥Y p) :
    LightCap u Y (K^p) := by
  have hm : v.base ∈ Q.places wt := by
    have hh := hs ∅ (trace_empty _)
    simpa [weight] using hh row_first
  obtain ⟨⟨t,j⟩,htj,he⟩ := mem_image.mp hm
  obtain ⟨ht',hj⟩ := mem_product.mp htj
  have hv : Q.base+t+j = v.base := he
  have hl := Node.level_lt hj
  intro n
  refine (ht t ht').rank_card (fun x : ↥Y => hp x.val) (a:=v.base) ?_ hw n
  intro I hi
  have hI := Tree.extend_ideal hi
  have hz := hs _ hI
  have hy := (weight_mono u (Tree.mem_traces.mp hI).1).trans hd
  rw [Tree.extend_weight] at hz hy
  refine mem_filter.mpr ⟨hz row_first,?_⟩
  rw [abs_le]
  omega

end Erdos1183.Terminal
