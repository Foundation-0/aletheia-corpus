import Erdos1183.TerminalMainSites

/-! The horizontal rank estimate restricted to any prescribed starts.
The secondary term keeps this same restriction on the center. -/

namespace Erdos1183.Terminal
open Finset Neighbourhood
open scoped Classical

variable {S : Finset ℕ} {v : RunRow} {D : Neighbourhood}
variable {j q i w k R M : ℕ}

theorem triple_to_rare (hj : v.base+j ∈ verticalPositions S M v)
    (ht : D.Triple (verticalPositions S M v) q i (v.base+j)) :
    j ∈ rareCenters D S M v q i := by
  obtain ⟨t,ht,hn,hle,hminus,hplus⟩ := ht
  obtain ⟨_,hhi,hr⟩ := verticalPositions_mem.mp hj
  obtain ⟨hl,_,hm⟩ := verticalPositions_mem.mp hminus
  obtain ⟨_,hu,hp⟩ := verticalPositions_mem.mp hplus
  refine mem_filter.mpr ⟨mem_success.mpr ⟨by omega,?_⟩,t,ht,by omega,hn,hm,hp⟩
  intro u hu
  have he : u = v := by simpa using hu
  rwa [he]

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {Y : Finset α}

theorem AllStarts.filtered_count (h : AllStarts S wt Y v)
    (hg : D.Guard (verticalPositions S (weight wt Y) v) k) (hk : 0 < k)
    (hpos : ∀ x, 0 < wt x) (hq : ∀ i, 0 < i → i ≤ k*k*k → i ∣ q)
    (hw : WidthLE ↥Y w)
    (hr : D.FibreInput (verticalPositions S (weight wt Y) v) q
      (latticeRadius w (D.errorSize k)) R ↥Y) (X : Finset ℕ) :
    ((Tree.traces Y).filter fun I => weight wt I ∈ X).card ≤ X.card*fibreCost k 1 +
      (rareCenters D S (weight wt Y) v q (pairRadius (D.errorSize k)) ∩ X).card*
        fibreCost k R := by
  let A := verticalPositions S (weight wt Y) v
  let B := rareCenters D S (weight wt Y) v q (pairRadius (D.errorSize k))
  let u := inducedWeight wt Y
  let L := rankFamily u
  have hs : ∀ I, IsIdeal I → v.base + weight u I ∈ A := by
    intro I hi
    have hh := h.positions _ (Tree.extend_ideal hi)
    rwa [Tree.extend_weight] at hh
  have hp : ∀ x, 0 < u x := fun x => hpos x.val
  have hgood : ∀ j ∈ X \ B, (L j).card ≤ fibreCost k 1 := by
    intro j hj
    by_contra! hl
    obtain ⟨I,hi⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hl)
    obtain ⟨hi,hj'⟩ := mem_filter.mp hi
    have hv := hs I (mem_ideals.mp hi)
    rw [hj'] at hv
    exact (mem_sdiff.mp hj).2 (triple_to_rare hv (hg.triple hk hp hs hq hl))
  have hbad : ∀ j ∈ B ∩ X, (L j).card ≤ fibreCost k R :=
    fun j _ => hg.fibre_count hk hp hs hq hw hr j
  let G := (X \ B).biUnion L
  let H := (B ∩ X).biUnion L
  have hu : ((Tree.traces Y).filter fun I => weight wt I ∈ X) ⊆
      (G ∪ H).image Tree.extend := by
    intro I hi
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    have he := Tree.extend_restrict (Tree.mem_traces.mp hi).1
    refine mem_image.mpr ⟨Tree.restrict Y I,?_,he⟩
    have hv : Tree.restrict Y I ∈ L (weight wt I) := by
      refine mem_filter.mpr ⟨?_,(Tree.extend_weight wt _).symm.trans (congrArg _ he)⟩
      rw [← Tree.trace_univ]
      exact Tree.restrict_trace (by rwa [Tree.extend_full])
    by_cases hb : weight wt I ∈ B
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_inter.mpr ⟨hb,hx⟩,hv⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨hx,hb⟩,hv⟩)
  refine (card_le_card hu).trans (card_image_le.trans
    ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)))
  · exact (union_cost Subset.rfl hgood).trans
      (Nat.mul_le_mul_right _ (card_le_card sdiff_subset))
  · exact union_cost Subset.rfl hbad

end Erdos1183.Terminal

