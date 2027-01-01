import Erdos1183.TerminalOrdinary

/-! The ordinary RUN count uses a single paired-start test per
boundary item. The test must count traces after allowing for rank
multiplicities and applies to every admissible choice of base. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {F B Y : Finset α} {wt : α → ℕ} {E : Finset (Finset α)}
variable {ok : ℕ → Prop} {s A g p u r z R a : ℕ} {S : Finset ℕ}

def DoubleTest (wt : α → ℕ) (B Y : Finset α) (ok : ℕ → Prop)
    (S : Finset ℕ) (r R : ℕ) : Prop :=
  ∀ e, ok e → ∀ x ∈ B, ∀ b, ∃ T : Finset (Finset α), T.card ≤ R ∧
    ∀ Z ∈ Tree.traces Y, row (b+weight wt Z) e r ⊆ S →
      row (b+weight wt Z+wt x) e r ⊆ S → Z ∈ T

noncomputable def excess (E : Finset (Finset α)) (Y : Finset α) (A : ℕ) :=
  (Tree.traces Y).filter fun Z => 3*2^A < (fibre E Y Z).card

theorem RunData.excess_count (h : RunData wt E F B Y ok s A g p u)
    (hw : ∀ x, 0 < wt x) (ho : ∀ e, ok e → 0 < e)
    (hcap : ∀ e, ok e → RowBound (idealWeights (inducedWeight wt F)) e A)
    (hg : A ≤ s+z) (hl : r+(z+1)*z ≤ s) (hm : r+p+g ≤ s)
    (hn : ¬Separated (inducedWeight wt F) ok r)
    (hy : ConvexPart Y) (ha : Apart F Y) (hs : ∀ U, IsIdeal U → a+weight wt U ∈ S)
    (ht : DoubleTest wt B Y ok S r R) : (excess E Y A).card ≤ B.card * R := by
  by_cases hne : (excess E Y A).Nonempty
  · obtain ⟨Z,hz⟩ := hne
    have hlarge := h.large_safe (mem_filter.mp hz).2
    obtain ⟨I,hi⟩ := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hlarge)
    obtain ⟨e,G,V,he,hflat,hcard,hG,hV,hcom⟩ := common_movers
      (fun x : ↥F => hw x.1) ho hcap hg hl hn (mem_filter.mp hi).2
    let T := fun x =>
      (Tree.traces Y).filter fun Z =>
        (neighbors (Tree.extend G) x).card < p+g ∧ CanSwitch Y Z x
    have hsub : excess E Y A ⊆ B.biUnion T := by
      intro Z hz
      obtain ⟨hz,ht⟩ := mem_filter.mp hz
      obtain ⟨x,hx,hn,hsw⟩ := h.sparse hG hV hcom ht
      exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hz,hn,hsw⟩⟩
    refine union_cost hsub ?_
    intro x hx
    by_cases hnx : (T x).Nonempty
    · obtain ⟨Z,hz⟩ := hnx
      have hr : r+(neighbors (Tree.extend G) x).card ≤ (Tree.extend G).card := by
        have := (mem_filter.mp hz).2.1
        rw [extend_card]
        omega
      obtain ⟨b,hb⟩ := hflat.extend.switch_rows hy (ha.sub (Tree.extend_sub G) Subset.rfl)
        hs x hr
      obtain ⟨U,hu,hu'⟩ := ht e he x hx b
      refine (card_le_card ?_).trans hu
      intro Z hz
      obtain ⟨hz,-,hcan⟩ := mem_filter.mp hz
      have hrows := hb Z hz hcan
      exact hu' Z hz hrows.1 hrows.2
    · rw [not_nonempty_iff_eq_empty.mp hnx,card_empty]
      exact Nat.zero_le _
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty]
    exact Nat.zero_le _

theorem RunData.estimate (h : RunData wt E F B Y ok s A g p u)
    (hx : (excess E Y A).card ≤ R) :
    E.card ≤ (Tree.traces Y).card * (3*2^A) + R*2^(A+u+p) := by
  let P := fun Z => (fibre E Y Z).card ≤ 3*2^A
  let T := (Tree.traces Y).filter P
  have hu : E ⊆ T.biUnion (fibre E Y) ∪ (excess E Y A).biUnion (fibre E Y) := by
    intro I hi
    have hz : Y ∩ I ∈ Tree.traces Y := by
      rw [inter_comm]
      exact Tree.trace_of_ideal Y (h.ideal _ hi)
    have hm : I ∈ fibre E Y (Y ∩ I) := mem_fibre.mpr ⟨hi,rfl⟩
    rcases le_or_gt (fibre E Y (Y ∩ I)).card (3*2^A) with hp | hp
    · exact mem_union_left _ (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hz,hp⟩,hm⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hz,hp⟩,hm⟩)
  refine (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · have hb : ∀ Z ∈ T, (fibre E Y Z).card ≤ 3*2^A := fun _ hz => (mem_filter.mp hz).2
    exact (union_cost Subset.rfl hb).trans (Nat.mul_le_mul_right _ (card_filter_le _ _))
  · exact (union_cost Subset.rfl (fun Z _ => h.crude_fibre Z)).trans (Nat.mul_le_mul_right _ hx)

theorem ordinary_run (h : RunData wt E F B Y ok s A g p u)
    (hw : ∀ x, 0 < wt x) (ho : ∀ e, ok e → 0 < e)
    (hcap : ∀ e, ok e → RowBound (idealWeights (inducedWeight wt F)) e A)
    (hg : A ≤ s+z) (hl : r+(z+1)*z ≤ s) (hm : r+p+g ≤ s)
    (hn : ¬Separated (inducedWeight wt F) ok r)
    (hy : ConvexPart Y) (ha : Apart F Y) (hs : ∀ U, IsIdeal U → a+weight wt U ∈ S)
    (ht : DoubleTest wt B Y ok S r R) :
    E.card ≤ (Tree.traces Y).card * (3*2^A) + B.card * R*2^(A+u+p) :=
  h.estimate (h.excess_count hw ho hcap hg hl hm hn hy ha hs ht)

end Erdos1183.Terminal
