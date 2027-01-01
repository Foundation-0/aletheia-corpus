import Erdos1183.TerminalColumns
import Erdos1183.TerminalOrient

/-! An arbitrary ideal on the incidence columns agrees with an input
threshold on all increasing coordinates, and with a second threshold
on all decreasing coordinates. -/

namespace Erdos1183.Terminal.Columns

open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α] [Fintype α] [LinearOrder β]
variable {E : Finset (Finset α)} {I J : Finset α} {U : Finset ↥(active E)} {x : α}
variable {key : Finset α → β} {K : IdealKey α}

structure Cut (key : Finset α → β) (U : Finset ↥(active E)) (I : Finset α) : Prop where
  mem : I ∈ E
  left : ∀ x ∈ expand U, ∃ J ∈ E, key J ≤ key I ∧ x ∈ J
  right : ∀ x, x ∉ expand U → ∃ J ∈ E, key I ≤ key J ∧ x ∉ J

theorem exists_cut (key : Finset α → β) (hE : E.Nonempty) (U : Finset ↥(active E)) :
    ∃ I, Cut key U I := by
  let L := fun I => E.filter fun J => key J < key I
  let W := E.filter fun I => Accept U (L I)
  have hw : W.Nonempty := by
    obtain ⟨I,hi,hm⟩ := exists_min_image E key hE
    have he : L I = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro J hj
      exact (not_lt_of_ge (hm J (mem_filter.mp hj).1)) (mem_filter.mp hj).2
    exact ⟨I,mem_filter.mpr ⟨hi,Or.inl he⟩⟩
  obtain ⟨I,hi,hmax⟩ := exists_max_image W key hw
  obtain ⟨hi,hacc⟩ := mem_filter.mp hi
  refine ⟨I,hi,?_,?_⟩
  · intro x hx
    have hx' := mem_expand.mp hx
    let V := E.filter fun J => x ∈ J
    have hn : V.Nonempty := by
      by_contra! h
      apply not_accept_full hE U
      refine hx'.down ?_
      intro J hj
      exact mem_miss.mpr ⟨hj,fun hm =>
        notMem_empty J (h ▸ (show J ∈ V from mem_filter.mpr ⟨hj,hm⟩))⟩
    obtain ⟨J,hj,hm⟩ := exists_min_image V key hn
    obtain ⟨hJ,hxJ⟩ := mem_filter.mp hj
    have ha : Accept U (L J) := by
      refine hx'.down ?_
      intro T ht
      obtain ⟨ht,hlt⟩ := mem_filter.mp ht
      exact mem_miss.mpr ⟨ht,fun h => (not_le_of_gt hlt) (hm _ (mem_filter.mpr ⟨ht,h⟩))⟩
    exact ⟨J,hJ,hmax _ (mem_filter.mpr ⟨hJ,ha⟩),hxJ⟩
  · intro x hx
    by_contra! h
    apply hx
    refine mem_expand.mpr (hacc.down ?_)
    intro J hj
    obtain ⟨hj,hn⟩ := mem_miss.mp hj
    exact mem_filter.mpr ⟨hj,lt_of_not_ge (fun hle => hn (h J hj hle))⟩

theorem Cut.agrees (h : Cut key U I)
    (hr : ∀ A ∈ E, ∀ B ∈ E, key A ≤ key B → x ∈ A → x ∈ B) :
    x ∈ expand U ↔ x ∈ I := by
  constructor
  · intro hx
    obtain ⟨J,hj,hj',hm⟩ := h.left x hx
    exact hr _ hj _ h.mem hj' hm
  · intro hx
    by_contra hn
    obtain ⟨J,hj,hj',hm⟩ := h.right x hn
    exact hm (hr _ h.mem _ hj hj' hx)

def reverseKey (K : IdealKey α) (I : Finset α) := OrderDual.toDual (K.idx I)

theorem Cut.rising (h : Cut K.idx U I) (hr : Rising K E x) : x ∈ expand U ↔ x ∈ I :=
  h.agrees hr

theorem Cut.falling (h : Cut (reverseKey K) U I) (hr : Falling K E x) :
    x ∈ expand U ↔ x ∈ I :=
  h.agrees (fun _ ha _ hb hle => hr _ hb _ ha hle)

end Erdos1183.Terminal.Columns
