import Erdos1183.TerminalTriple
import Erdos1183.TerminalJointLift

/-! Main deterministic FIBRE bound. The main count uses only constant
multiplicity, while the sparse triple allowance can afford the full
trajectory multiplicity loss. -/

namespace Erdos1183.Terminal.Neighbourhood

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {D : Neighbourhood} {wt : α → ℕ} {S : Finset ℕ}
variable {q k a w R : ℕ} {Y : Finset α}

theorem Guard.fibre (h : D.Guard S k) (hk : 0 < k)
    (hpos : ∀ x, 0 < wt x) (hs : ∀ X, IsIdeal X → a+weight wt X ∈ S)
    (hq : ∀ i, 0 < i → i ≤ k*k*k → i ∣ q) (hw : WidthLE α w)
    (hr : D.FibreInput S q (latticeRadius w (D.errorSize k)) R α) :
    (ideals α).card ≤ S.card*fibreCost k 1 +
      (D.exceptional S q (pairRadius (D.errorSize k))).card*fibreCost k R := by
  let W := D.exceptional S q (pairRadius (D.errorSize k))
  let L := fun y => rankFamily wt (y-a)
  let T := (S \ W).filter fun y => a ≤ y
  have hu : ideals α ⊆ T.biUnion L ∪ W.biUnion L := by
    intro I hi
    let y := a+weight wt I
    have hm : I ∈ L y := mem_filter.mpr ⟨hi,by simp [y]⟩
    by_cases he : y ∈ W
    · exact mem_union_right _ (mem_biUnion.mpr ⟨y,he,hm⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨y,mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hs _ (mem_ideals.mp hi),he⟩,Nat.le_add_right _ _⟩,hm⟩)
  have hgood : ∀ y ∈ T, (L y).card ≤ fibreCost k 1 := by
    intro y hy
    obtain ⟨hmem,hle⟩ := mem_filter.mp hy
    obtain ⟨hs',hne⟩ := mem_sdiff.mp hmem
    by_contra! hlarge
    have ht := h.triple hk hpos hs hq (t := y-a) hlarge
    rw [Nat.add_sub_of_le hle] at ht
    exact hne (mem_filter.mpr ⟨hs',ht⟩)
  have hbad : ∀ y ∈ W, (L y).card ≤ fibreCost k R :=
    fun y _ => h.fibre_count hk hpos hs hq hw hr _
  refine (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · exact (union_cost Subset.rfl hgood).trans
      (Nat.mul_le_mul_right _ (card_le_card ((filter_subset _ _).trans sdiff_subset)))
  · exact union_cost Subset.rfl hbad

theorem Guard.light (h : D.Guard S k) (hk : 0 < k)
    (hpos : ∀ x, 0 < wt x) (hs : ∀ Z ∈ Tree.traces Y, a+weight wt Z ∈ S)
    (hq : ∀ i, 0 < i → i ≤ k*k*k → i ∣ q) (hw : WidthLE ↥Y w)
    (hr : D.FibreInput S q (latticeRadius w (D.errorSize k)) R ↥Y) :
    LightCap wt Y (fibreCost k R) ∧
      (Tree.traces Y).card ≤ S.card*fibreCost k 1 +
        (D.exceptional S q (pairRadius (D.errorSize k))).card*fibreCost k R := by
  have hs' : ∀ I, IsIdeal I → a+weight (inducedWeight wt Y) I ∈ S := by
    intro I hi
    have hh := hs _ (Tree.extend_ideal hi)
    rwa [Tree.extend_weight] at hh
  rw [Tree.card_traces_ideals]
  exact ⟨h.fibre_count hk (fun x : ↥Y => hpos x.1) hs' hq hw hr,
    h.fibre hk (fun x : ↥Y => hpos x.1) hs' hq hw hr⟩

end Erdos1183.Terminal.Neighbourhood
