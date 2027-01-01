import Erdos1183.TerminalProjectionLift
import Erdos1183.TerminalMovers
import Erdos1183.TerminalSwitch

/-! Deterministic data needed to count a run. Keep one heavy projection,
one boundary and an unrestricted light trace. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {F B Y Z : Finset α} {wt : α → ℕ} {E : Finset (Finset α)}
variable {ok : ℕ → Prop} {s A g p u r z : ℕ}

structure RunData (wt : α → ℕ) (E : Finset (Finset α)) (F B Y : Finset α)
    (ok : ℕ → Prop) (s A g p u : ℕ) : Prop where
  varies : Varies E ((F ∪ B) ∪ Y)
  ideal : ∀ I ∈ E, IsIdeal I
  size : B.card ≤ 2^g
  boundary : (traces E B).card ≤ 2^p
  total : (project E F).card ≤ 2^(A+u)
  discard : ((project E F).filter fun I => ¬CoveredAt (inducedWeight wt F) ok s I).card * 2^p ≤ 2^A

variable {ι : Type*} {t j Q : ℕ}

omit [Fintype α] in
theorem RunData.of_estimates (D : Finset ι) (d : ι → ℕ) (W : ι → Finset (Finset ↥F))
    (hv : Varies E ((F ∪ B) ∪ Y)) (hi : ∀ I ∈ E, IsIdeal I)
    (hg : B.card ≤ 2^g) (hb : (traces E B).card ≤ 2^p)
    (hc : ∀ I ∈ project E F, ∃ i ∈ D, I ∈ W i)
    (hd : D.card ≤ 2^j) (he : ∀ i ∈ D, Estimate (inducedWeight wt F) (d i) Q A t (W i))
    (hok : ∀ i ∈ D, ∀ e, Step (d i) Q e → ok e)
    (hz : 10*(t+(p+j)) ≤ A) (hs : s ≤ A+1-10*(t+(p+j))) :
    RunData wt E F B Y ok s A g p (t+j) := by
  obtain ⟨h1,h2⟩ := aggregate D d W ok hc hd he hok hz hs
  refine ⟨hv,hi,hg,hb,?_,?_⟩
  · rwa [← Nat.add_assoc]
  · exact (Nat.mul_le_mul_right (2^p) h2).trans_eq
      (by rw [← Nat.pow_add,show A-p+p = A by omega])

noncomputable def safeFibre (wt : α → ℕ) (E : Finset (Finset α)) (F Y Z : Finset α)
    (ok : ℕ → Prop) (s : ℕ) :=
  (fibre E Y Z).filter fun I => CoveredAt (inducedWeight wt F) ok s (Tree.restrict F I)

omit [Fintype α] in
theorem RunData.large_safe (h : RunData wt E F B Y ok s A g p u)
    (hz : 3*2^A < (fibre E Y Z).card) :
    2*2^A < (safeFibre wt E F Y Z ok s).card := by
  let P := fun I => CoveredAt (inducedWeight wt F) ok s I
  let C := fun I => P (Tree.restrict F I)
  let H := (fibre E Y Z).filter fun I => ¬C I
  let W := (project E F).filter fun I => ¬P I
  have hv : Varies H (F ∪ B) := (h.varies.fibre Z).sub (filter_subset _ _)
  have he : H ⊆ E := fun _ hi => (mem_fibre.mp (mem_filter.mp hi).1).1
  have hw : ∀ I ∈ H, Tree.restrict F I ∈ W := fun I hi =>
    mem_filter.mpr ⟨mem_image_of_mem _ (he hi),(mem_filter.mp hi).2⟩
  have h1 : H.card ≤ 2^A := (hv.projection_count he h.boundary hw).trans h.discard
  have h2 : (safeFibre wt E F Y Z ok s).card + H.card = (fibre E Y Z).card :=
    card_filter_add_card_filter_not C
  omega

omit [Fintype α] in
theorem RunData.sparse (h : RunData wt E F B Y ok s A g p u)
    {G V : Finset ↥F} (hG : G ⊆ V) (hV : V.card ≤ A)
    (hvar : CommonMovers (CoveredAt (inducedWeight wt F) ok s) V)
    (hz : 3*2^A < (fibre E Y Z).card) :
    ∃ x ∈ B, (neighbors (Tree.extend G) x).card < p+g ∧ CanSwitch Y Z x := by
  let H := safeFibre wt E F Y Z ok s
  have he : H ⊆ E := fun _ hi => (mem_fibre.mp (mem_filter.mp hi).1).1
  have hv : Varies H (Tree.extend V ∪ B) :=
    hvar.lift ((h.varies.fibre Z).sub (filter_subset _ _)) (fun _ hi => (mem_filter.mp hi).2)
  have hb : (traces H B).card ≤ 2^p := (card_le_card (image_mono _ he)).trans h.boundary
  have hi : ∀ I ∈ H, IsIdeal I := fun _ hI => h.ideal _ (he hI)
  obtain ⟨x,hx,hn,I,hI,J,hJ,hxI,hxJ⟩ :=
    sparse_boundary hv hi (Tree.extend_mono hG) (by rwa [extend_card]) h.size hb
      (h.large_safe hz)
  exact ⟨x,hx,hn,I,J,hi _ hI,hi _ hJ,(mem_fibre.mp (mem_filter.mp hI).1).2,
    (mem_fibre.mp (mem_filter.mp hJ).1).2,hxI,hxJ⟩

omit [Fintype α] in
theorem RunData.crude_fibre (h : RunData wt E F B Y ok s A g p u) (Z : Finset α) :
    (fibre E Y Z).card ≤ 2^(A+u+p) := by
  rw [Nat.pow_add]
  exact (h.varies.fixed_projection_count Z h.boundary).trans (Nat.mul_le_mul_right _ h.total)

theorem RunData.crude (h : RunData wt E F B Y ok s A g p u) :
    E.card ≤ (Tree.traces Y).card * 2^(A+u+p) := by
  apply union_cost (L := fibre E Y) _ (fun Z _ => h.crude_fibre Z)
  intro I hi
  refine mem_biUnion.mpr ⟨Y ∩ I,?_,mem_fibre.mpr ⟨hi,rfl⟩⟩
  rw [inter_comm]
  exact Tree.trace_of_ideal Y (h.ideal _ hi)

end Erdos1183.Terminal
