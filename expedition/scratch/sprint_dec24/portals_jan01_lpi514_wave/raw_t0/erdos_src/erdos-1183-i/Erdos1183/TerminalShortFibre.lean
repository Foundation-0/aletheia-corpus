import Erdos1183.TreeVertical
import Erdos1183.TerminalRemoteBox
import Erdos1183.WordKey

/-! A guard still identifies all the large-multiplicity centres.
The fee on those centres may now be any independently established
rank bound, including the rectangle and width estimate. -/

namespace Erdos1183.Terminal.Run
open Finset Word Neighbourhood
open scoped Classical
noncomputable section

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {wt : α → ℕ} {S X : Finset ℕ} {Y : Finset α}
variable {U : Layout} {v : RunRow} {M H a l k R : ℕ}

structure ShortFibre (U : Layout) (S : Finset ℕ) (n H a l k : ℕ) (v : RunRow) where
  c : ℕ
  q : ℕ
  ha : a ≤ c
  hc : c ≤ H
  width : n ≤ U.D c
  positive : 0 < k
  divides : ∀ t, 0 < t → t ≤ k*k*k → t ∣ q
  guards : SquareLaw (U.plus H a l) (verticalPositions S n v) k v.gaps v.step

def centerStarts (D : Neighbourhood) (S : Finset ℕ) (M : ℕ) (v : RunRow) (q i : ℕ) :=
  (success S M [v]).filter fun j =>
    ∃ t : ℕ, 0 < t ∧ t ≤ j ∧ j+t ≤ M ∧ D.Near q i t ∧
      j-t ∈ success S M [v] ∧ j+t ∈ success S M [v]

theorem center_mem {q i j : ℕ} {D : Neighbourhood}
    (hj : v.base+j ∈ verticalPositions S M v)
    (ht : D.Triple (verticalPositions S M v) q i (v.base+j)) :
    j ∈ centerStarts D S M v q i := by
  obtain ⟨t,ht,hn,hle,hm,hp⟩ := ht
  obtain ⟨s,hs,he⟩ := mem_image.mp hj
  obtain ⟨u,hu,hue⟩ := mem_image.mp hm
  obtain ⟨z,hz,hze⟩ := mem_image.mp hp
  have hz' := (mem_success.mp hz).1
  refine mem_filter.mpr ⟨?_,t,ht,by omega,by omega,hn,?_,?_⟩
  · rwa [show j = s by omega]
  · rwa [show j-t = u by omega]
  · rwa [show j+t = z by omega]

def ShortFibre.centers (f : ShortFibre U S M H a l k v) :=
  let D := U.remoteBox a f.c v.step v.gaps
  centerStarts D S M v f.q (pairRadius (D.errorSize k))

theorem ShortFibre.count (f : ShortFibre U S (weight wt Y) H a l k v)
    (hs : AllStarts X wt Y v) (hx : X ⊆ S) (hp : ∀ x, 0 < wt x)
    (hcap : LightCap wt Y R) (T : Finset ℕ) :
    ((Tree.traces Y).filter fun I => weight wt I ∈ T).card ≤ T.card*fibreCost k 1 +
      (f.centers ∩ T).card*R := by
  let A := verticalPositions S (weight wt Y) v
  let u := inducedWeight wt Y
  let L := rankFamily u
  have hs' : AllStarts S wt Y v := fun Z hz => (hs Z hz).trans hx
  have hz : ∀ I, IsIdeal I → v.base + weight u I ∈ A := by
    intro I hi
    have hh := hs'.positions _ (Tree.extend_ideal hi)
    rwa [Tree.extend_weight] at hh
  have hw : ∀ x, 0 < u x := fun x => hp x.val
  have hg := Layout.guard_remote f.ha f.hc
    (fun _ hx _ hy => (verticalPositions_diameter hx hy).trans f.width) f.guards
  have hgood : ∀ j ∈ T \ f.centers, (L j).card ≤ fibreCost k 1 := by
    intro j hj
    by_contra! hl
    obtain ⟨I,hi⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hl)
    obtain ⟨hi,hj'⟩ := mem_filter.mp hi
    have hv := hz I (mem_ideals.mp hi)
    rw [hj'] at hv
    exact (mem_sdiff.mp hj).2
      (center_mem hv (hg.triple f.positive hw hz f.divides hl))
  let G := (T \ f.centers).biUnion L
  let B := (f.centers ∩ T).biUnion L
  have hu : ((Tree.traces Y).filter fun I => weight wt I ∈ T) ⊆
      (G ∪ B).image Tree.extend := by
    intro I hi
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    have he := Tree.extend_restrict (Tree.mem_traces.mp hi).1
    refine mem_image.mpr ⟨Tree.restrict Y I,?_,he⟩
    have hv : Tree.restrict Y I ∈ L (weight wt I) := by
      refine mem_filter.mpr ⟨mem_ideals.mpr (Tree.restrict_ideal hi),?_⟩
      exact (Tree.extend_weight wt _).symm.trans (congrArg _ he)
    by_cases hb : weight wt I ∈ f.centers
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_inter.mpr ⟨hb,hx⟩,hv⟩)
    exact mem_union_left _ (mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨hx,hb⟩,hv⟩)
  refine (card_le_card hu).trans (card_image_le.trans
    ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)))
  · exact (union_cost Subset.rfl hgood).trans
      (Nat.mul_le_mul_right _ (card_le_card sdiff_subset))
  · exact union_cost Subset.rfl (fun j _ => hcap j)

end
end Erdos1183.Terminal.Run
