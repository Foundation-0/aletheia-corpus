import Erdos1183.TerminalColumnError

/-! Every generated ideal rank lies in the same enlarged difference
neighbourhood as the original equal rank, with no dependence on the
number of lattice terms. -/

namespace Erdos1183.Terminal.Neighbourhood

open Finset Columns
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {D : Neighbourhood} {wt : α → ℕ} {K : IdealKey α} {E : Finset (Finset α)}
variable {I J : Finset α} {q P N w t i : ℕ} {c : α → Fin w}
variable {U : Finset ↥(active E)}

def latticeRadius (w N : ℕ) := pairRadius N+2*(w*N)+2*N+2*(w*N)

theorem OrderedRank.near_rank (h : D.OrderedRank wt K E P N t)
    (hq : ∀ a, 0 < a → a ≤ P → a ∣ q) (hw : WidthLE α w)
    (hp : D.PairNear wt E q (pairRadius N)) (hE : E.Nonempty)
    (U : Finset ↥(active E)) :
    D.Near q (latticeRadius w N) ((weight wt (expand U) : ℤ)-t) := by
  obtain ⟨I,hi⟩ := exists_cut K.idx hE U
  obtain ⟨J,hj⟩ := exists_cut (reverseKey K) hE U
  obtain ⟨c,hc⟩ := hw.chain_cover
  have h1 := h.added hc hi
  have h2 := h.removed hc hi
  rw [← h.rank _ hi.mem,weight_gap]
  rcases le_total (K.idx I) (K.idx J) with hle | hle
  · have hs : ∀ x ∈ expand U \ I, D.Small P (wt x) := by
      intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      apply Classical.byContradiction
      intro hg
      rcases h.oriented x (mem_visible.mpr hg) with hr | hf
      · exact hn ((hi.rising hr).mp hx)
      · exact hn (hf _ hi.mem _ hj.mem hle ((hj.falling hf).mp hx))
    have he : ∀ x ∈ D.visible wt P, x ∈ I \ expand U ↔ x ∈ I \ J := by
      intro x hx
      rcases h.oriented x hx with hr | hf
      · simp only [mem_sdiff,hi.rising hr]
        exact ⟨fun h => (h.2 h.1).elim,fun h => (h.2 (hr _ hi.mem _ hj.mem hle h.1)).elim⟩
      · rw [mem_sdiff,mem_sdiff,hj.falling hf]
    have hgap := (hp _ hi.mem _ hj.mem).adjust hq h2 (h.diff _ hi.mem _ hj.mem hle) he
    rw [← neg_sub]
    exact (hgap.sub (small_weight hq hs h1)).neg
  · have hs : ∀ x ∈ I \ expand U, D.Small P (wt x) := by
      intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      apply Classical.byContradiction
      intro hg
      rcases h.oriented x (mem_visible.mpr hg) with hr | hf
      · exact hn ((hi.rising hr).mpr hx)
      · exact hn ((hj.falling hf).mpr (hf _ hj.mem _ hi.mem hle hx))
    have he : ∀ x ∈ D.visible wt P, x ∈ expand U \ I ↔ x ∈ J \ I := by
      intro x hx
      rcases h.oriented x hx with hr | hf
      · simp only [mem_sdiff,hi.rising hr]
        exact ⟨fun h => (h.2 h.1).elim,fun h => (h.2 (hr _ hj.mem _ hi.mem hle h.1)).elim⟩
      · rw [mem_sdiff,mem_sdiff,hj.falling hf]
    have hgap := (hp _ hj.mem _ hi.mem).adjust hq h1 (h.diff _ hj.mem _ hi.mem hle) he
    exact hgap.sub (small_weight hq hs h2)

end Erdos1183.Terminal.Neighbourhood
