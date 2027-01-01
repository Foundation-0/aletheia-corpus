import Erdos1183.TreePiecePrice
import Erdos1183.TerminalShortRank

/-! An intermediate bound uses only a rectangle cap and an AP cap.
A small dissociated cube would violate the rectangle cap. Thus any
large antichain exposes a long AP, and each rank has at most K^w
ideals. No disjoint packing of large two-dimensional grids is needed. -/

namespace Erdos1183.Tree.Pieces
open Finset Terminal Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {α : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {S : Finset ℕ} {wt : α → ℕ} {a x n k B w D L p K : ℕ}
    {bad : Finset ℕ → Prop}

theorem capped_width (hw : ∀ i, 0 < wt i)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hc : CubeFree S p) (hb : ProductBound 2 ((D+1)*(L+1)) p D)
    (hr : ∀ d, 0 < d → RowBound S d L) : WidthLE α ((D+1)*(L+1)) := by
  intro X hx
  by_contra! h
  obtain ⟨Y,hy,hY⟩ := exists_subset_card_eq h.le
  have hh := (hx.sub hy).expose hs
  have he := SparseAnti.of_cube hc hb hw hs Y (hx.sub hy) hY.le
  obtain ⟨i,_,y,hrow⟩ := (binary_shifts wt Y).ap (Nat.succ_pos _) hY.ge he
  exact (Nat.lt_succ_self _).not_ge (hr _ (hw i) (row_shift hh hrow))

theorem by_rank (hw : ∀ i, 0 < wt i) (hn : weight wt univ+1 ≤ n)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hr : RectangleFree S K) (hc : WidthLE α w) :
    (ideals α).card ≤ n * K^w := by
  have hu : ideals α ⊆ (range n).biUnion (rankFamily wt) := by
    intro I hi
    have hc := weight_mono wt (subset_univ I)
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (by omega : weight wt I < n),
      mem_filter.mpr ⟨hi,rfl⟩⟩
  refine (card_le_card hu).trans ((union_cost _ _ (fun t _ =>
    hr.rank_card hw hs hc t)).trans ?_)
  rw [card_range]


theorem soft_bill (hw : ∀ i, 0 < wt i) (hn : 2 ≤ n) (he : weight wt univ+1 = n)
    (ht : Control bad wt S (n^(1024*B+1)))
    (hr : ∀ I, IsIdeal I → a+weight wt I ∈ S) (hb : bad S) :
    ∃ k, 0 < k ∧ k ≤ n ∧ Packed bad S k ∧ n^3 * (ideals α).card ≤ amount n B k := by
  have hz : ranks wt a univ ⊆ S := by
    intro z hu
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hu
    rw [trace_univ] at hi
    exact hr _ (mem_ideals.mp hi)
  by_contra! h
  have hall : ∀ j, j < n → Packed bad S (j+1) := by
    intro j
    induction j with
    | zero => exact fun _ => single hb
    | succ j ih =>
      intro hj
      have hp := h (j+1) (Nat.succ_pos _) hj.le (ih (by omega))
      have ha := (later hn (Nat.succ_pos j) B).trans_lt hp
      rw [← trace_univ] at ha
      have hm : 0 < n^(1024*B+1) := Nat.pow_pos (by omega)
      exact (packed ht hm hw hz (Nat.lt_of_mul_lt_mul_left ha)).mono hz
  have hm : Packed bad S n := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hall (n-1) (by omega)
  exact (h n (by omega) le_rfl hm).not_ge (last hw hn he B)

end
end Erdos1183.Tree.Pieces

